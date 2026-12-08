import Sudoku.DPRecordMapLoop
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.Subexp.SelectorProgram

/-!
# Fixed-control row iteration for weighted-cover tables

The input masks are ordinary framed records on stack 9. The record parser
uses registers 13, 14, 15 and stack 11; the arithmetic and lookup kernels
occupy the lower registers. This separation lets a fixed while loop retain
its state across each physical table update.
-/

namespace Sudoku.SmallCoverDPRowProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 16 25
abbrev Code := Cmd 16 25

def ports : RecordPrograms.Ports 16 25 where
  tag := 13
  present := 14
  found := 15
  source := 9
  payload := 11
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

/-- The parser reverses its payload. This actual transfer restores the
little-endian mask on the cell kernel's input stack 10. -/
def moveMask : Code := .call (StackRoutines.transferProgram 11 10 0 1)

def loaded (d : Data) (mask : List Bool) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks 10 mask⟩

theorem moveMask_eval (d : Data) (mask tail : List Bool) (h10 : d.stacks 10 = []) :
    Eval moveMask (3 * mask.length + 3)
      (RecordPrograms.state ports d false true false tail mask.reverse)
      (RecordPrograms.state ports (loaded d mask) false true false tail []) := by
  let before := RecordPrograms.state ports d false true false tail mask.reverse
  have ht := ListRegisterProgram.transfer_run (11 : Fin 25) 10 (0 : Fin 16) 1
    (by decide) (by decide) before.regs before.stacks
  have hlen : (before.stacks 11).length = mask.length := by
    simp [before, ports, RecordPrograms.state]
  rw [hlen] at ht
  apply Eval.call
  convert ht using 1
  apply congrArg₂ (fun regs store => Cfg.mk none regs store)
  · funext i
    fin_cases i <;>
      simp [before, loaded, ports, RecordPrograms.state, readRegs]
  · funext i
    fin_cases i <;>
      simp [before, loaded, ports, RecordPrograms.state,
        StackRoutines.transferStacks, h10]

/-- All work stacks are empty between mask records. The table, current
edge, weight and accumulating next table remain in their fixed locations. -/
def Quiet (d : Data) : Prop :=
  ∀ i : Fin 25, i ∉ ([9, 12, 14, 15, 16] : List (Fin 25)) → d.stacks i = []

theorem Quiet.mask_empty {d : Data} (h : Quiet d) : d.stacks 10 = [] :=
  h 10 (by decide)

theorem Quiet.payload_empty {d : Data} (h : Quiet d) : d.stacks 11 = [] :=
  h 11 (by decide)

theorem loaded_stack (d : Data) (mask : List Bool) : (loaded d mask).stacks 10 = mask := by
  simp [loaded]

theorem loaded_stack_frame (d : Data) (mask : List Bool) (i : Fin 25) (hi : i ≠ 10) :
    (loaded d mask).stacks i = d.stacks i := by simp [loaded, hi]

theorem loaded_high (d : Data) (mask : List Bool) (i : Fin 16) (hi : 13 ≤ i.val) :
    (loaded d mask).regs i = d.regs i := by
  have h0 : i ≠ 0 := by intro h; subst i; simp at hi
  have h1 : i ≠ 1 := by intro h; subst i; simp at hi
  simp [loaded, readRegs, h0, h1]

/-- Keys and values use the exact wire format read by the concrete
associative selector. Neither the binary mask nor weight is unary encoded. -/
def emitPair (payload : List Bool → List Bool) (mask : List Bool) : List Bool :=
  Encoding.frame mask ++ Encoding.frame (payload mask)

theorem prependFold_pairs (payload : List Bool → List Bool)
    (masks : List (List Bool)) (output : List Bool) :
    DPRecordMapLoop.prependFold (emitPair payload) masks output =
      Subexp.SelectorProgram.rawRecords
        (masks.reverse.map (fun mask => (mask, payload mask))) ++ output := by
  rw [DPRecordMapLoop.prependFold_eq]
  congr 1
  simp only [Subexp.SelectorProgram.rawRecords, List.flatMap_def, List.map_map] <;> rfl

end Sudoku.SmallCoverDPRowProgram
