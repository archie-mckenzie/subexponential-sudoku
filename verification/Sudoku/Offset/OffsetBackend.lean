import Sudoku.Offset.OffsetDispatch
import Sudoku.Offset.OffsetCompile
import Sudoku.Offset.OffsetFinal

/-! Compile the selector and both branches, run the sparse generator, then
attach the original board and recovery controllers. The machine is given
by the program expression itself, independently of all cost witnesses. -/
namespace Sudoku.Frontier.OffsetBackend
open Filter Asymptotics NativeAlgebra
open OAI.Algorithms.SubexponentialSAT BitProgram
open Offset
open SimplexRate (target)
open NativeSudokuDecision (answer)
open MachineSolverComparison (HaltsAfter worst)

set_option maxRecDepth 4096

/-- A trace for every forward input from the generator, including unscheduled
sizes. The only compiler surcharge here is the program's halt instruction. -/
theorem compiled_masks (p : Programs) (h : p.Correct) :
    ∃ U : ℕ → ℕ, DigitBatchRate.Majorized target (fun b => (U b:ℝ)) ∧
      ∀ b (w : Bits), w.length = b^6 → Programs.Admitted b w →
        DigitBatch.HeadRun (Offset.program p.code) w (answer b w) (U b:ℝ) := by
  obtain ⟨U,hu,run⟩ := h.run
  have one : (fun _ : ℕ => (1:ℝ)) =O[atTop] target := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [OffsetFinal.lower] with b hb
    simpa only [norm_one] using hb.1
  refine ⟨_,OffsetFinal.to_majorized (hu.add (.const one 1)),?_⟩
  intro b w hw ha
  obtain ⟨n,rn,hn⟩ := run b w hw ha
  obtain ⟨t,f,tr,out,ht⟩ := Offset.source_trace rn
  exact ⟨t,f,tr,congrArg List.head? out,Nat.cast_le.mpr (ht.trans (Nat.add_le_add_right hn 1))⟩

abbrev Device := Σ M : Computation.PrimitiveMachine, Fin M.tapeCount

noncomputable def attach {r s l : ℕ} (q : Program r s l) : Device :=
  let src := SudokuSolverPipeline.program q
  ⟨MachineCompiler.primitive src,src.outputStack⟩

/-- The physical controller restores the forward mask before testing it. -/
noncomputable def controller {r s l : ℕ} (q : Program r s l) : Device :=
  attach (DigitBatch.program OffsetPre.generator.program OffsetFinal.flipProgram
    (BitProgramPipeline.program OffsetFinal.flipProgram q))

noncomputable def build (p : Programs) := controller (Offset.program p.code)
noncomputable def machine (p : Programs) := (build p).1
noncomputable def output (p : Programs) : Fin (machine p).tapeCount := (build p).2

def Solves (m : Device) : Prop :=
  ∃ time : ∀ b, Board b → ℕ,
    (∀ b B, HaltsAfter m.1 m.2 B (time b B)) ∧
    ((fun b => Real.log ((worst time b:ℝ)+1)) =O[atTop] target) ∧
    ((fun b => Real.log ((worst time b:ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)))

def Verified : Prop := ∃ p : Programs, p.Correct ∧ Solves (build p)

private theorem pipeline (t : OffsetFinal.Tester) :
    Solves (attach (OffsetFinal.batch OffsetPre.generator t)) := by
  obtain ⟨B,cost,timed⟩ := OffsetFinal.timed OffsetPre.generator t
  obtain ⟨T,hd,ht⟩ := OffsetFinal.decision _ B
    (OffsetFinal.total OffsetPre.generator t) cost timed
  obtain ⟨hm,hr,_⟩ := OffsetFinal.of_contract _ T hd ht
  obtain ⟨time,halt,upper,strict⟩ := OffsetFinal.worst_case hm hr
  exact ⟨time,fun b w => (halt b w).1,upper,strict⟩

private theorem forward {r s l : ℕ} (q : Program r s l)
    (U : ℕ → ℕ) (hg : DigitBatchRate.Majorized target (fun b => (U b:ℝ)))
    (run : ∀ b (w : Bits), w.length = b^6 → Programs.Admitted b w →
      DigitBatch.HeadRun q w (answer b w) (U b:ℝ)) : Solves (controller q) :=
  pipeline (OffsetFinal.Tester.ofForward q U hg
    (fun b w hw hc => (run b w hw hc).total)
    (Eventually.of_forall fun b w hw hc => run b w hw (fun _ => hc)))

theorem solves (p : Programs) (h : p.Correct) : Solves (build p) := by
  obtain ⟨U,hg,run⟩ := compiled_masks p h
  exact forward (Offset.program p.code) U hg run

theorem solver {good : ℕ → Prop} {T : ℕ → ℕ}
    (large : ∀ b, cutoff ≤ b → good b) (budget : Budget target T)
    (fast : Fast (fun r : Record good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2])) : Verified := by
  obtain ⟨p,h⟩ := Programs.assemble large budget fast
  exact ⟨p,h,solves p h⟩

end Sudoku.Frontier.OffsetBackend
