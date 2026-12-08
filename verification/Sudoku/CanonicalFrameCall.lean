import Sudoku.DPRecordEmitProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
A generic state boundary for the already measured frame writer. Keeping
the caller's port maps abstract avoids normalizing the implementation of
`Function.extend` when this call is used at concrete candidate-table ports.
-/

namespace Sudoku.CanonicalFrameCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

def result {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (d : State R S) : State R S :=
  ⟨readRegs d.regs (reg 0) (reg 1) (some true),
    Function.update (Function.update d.stacks (stk 1) [])
      (stk 2) (Encoding.frame (d.stacks (stk 1)) ++ d.stacks (stk 2))⟩

/-- The exact writer endpoint includes the two iterator flag registers.
All other caller registers and unassigned stacks are retained. -/
theorem eval {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S)
    (hscratch : d.stacks (stk 3) = []) :
    Eval (.call (ProgramLinking.liftProgram DPRecordEmitProgram.emitFrameProgram reg stk))
      (8 * (d.stacks (stk 1)).length + 12) d (result reg stk d) := by
  let a := DPRecordEmitProgram.data (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (d.stacks (stk 0)) (d.stacks (stk 1)) (d.stacks (stk 2)) []
  let b := DPRecordEmitProgram.data true true (d.regs (reg 2))
    (d.stacks (stk 0)) [] (Encoding.frame (d.stacks (stk 1)) ++ d.stacks (stk 2)) []
  have ha : embedState reg stk d a = d := by
    apply embedState_eq reg stk hr hs
    · intro i; fin_cases i <;> rfl
    · intro i
      fin_cases i <;>
        simp [a, DPRecordEmitProgram.data, SubexpNormalizeProgram.filterState, hscratch]
    · intro i hi; rfl
    · intro i hi; rfl
  have hb : embedState reg stk d b = result reg stk d := by
    apply embedState_eq reg stk hr hs
    · intro i
      fin_cases i <;>
        simp [result, b, DPRecordEmitProgram.data, SubexpNormalizeProgram.filterState,
          readRegs, hr.eq_iff]
    · intro i
      fin_cases i <;>
        simp [result, b, DPRecordEmitProgram.data, SubexpNormalizeProgram.filterState,
          hs.eq_iff, hscratch]
    · intro i hi
      have h0 : i ≠ reg 0 := fun h => hi ⟨0, h.symm⟩
      have h1 : i ≠ reg 1 := fun h => hi ⟨1, h.symm⟩
      simp [result, readRegs, h0, h1]
    · intro i hi
      have h1 : i ≠ stk 1 := fun h => hi ⟨1, h.symm⟩
      have h2 : i ≠ stk 2 := fun h => hi ⟨2, h.symm⟩
      simp [result, h1, h2]
  have htrace := DPRecordEmitProgram.emitFrame_trace
    (d.stacks (stk 1)) (d.stacks (stk 0)) (d.stacks (stk 2))
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
  have h := eval_call_lifted DPRecordEmitProgram.emitFrameProgram reg stk d hr hs
    (a := a) (b := b) htrace
  rw [ha, hb] at h
  exact h

end Sudoku.CanonicalFrameCall
