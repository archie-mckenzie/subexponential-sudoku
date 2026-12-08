import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# An abstract-port boundary for the measured conditional record writer

The port maps remain abstract in the framing proof. Concrete callers can
specialize this theorem without normalizing the implementation of the
noncomputable state embedding. The called instruction table is fixed, and
its execution premise is discharged by the existing writer trace.
-/

namespace Sudoku.GreedyEmitIfSelectedCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

def result {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (d : State R S) (bits : List Bool) : State R S :=
  ⟨Function.update (Function.update (Function.update d.regs (reg 0) false)
      (reg 1) true) (reg 2) false,
    Function.update (Function.update d.stacks (stk 3) []) (stk 2)
      (if d.regs (reg 2) then true :: (Encoding.frame bits ++ d.stacks (stk 2))
       else d.stacks (stk 2))⟩

/-- A preserving call with the exact writer cost, including the halt that
becomes the return instruction. The payload is consumed, the two other
mapped stacks are preserved, and the iterator flags are reset. -/
theorem eval {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S)
    (bits : List Bool) (hpayload : d.stacks (stk 3) = bits.reverse) :
    Eval (.call (ProgramLinking.liftProgram SubexpNormalizeProgram.emitIfSelectedProgram reg stk))
      (SubexpNormalizeProgram.emitIfSelectedSteps (d.regs (reg 2)) bits + 1)
      d (result reg stk d bits) := by
  let a := SubexpNormalizeProgram.filterState
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (d.stacks (stk 0)) (d.stacks (stk 1)) (d.stacks (stk 2)) bits.reverse
  let b := SubexpNormalizeProgram.filterState false true false
    (d.stacks (stk 0)) (d.stacks (stk 1))
    (if d.regs (reg 2) then true :: (Encoding.frame bits ++ d.stacks (stk 2))
     else d.stacks (stk 2)) []
  have ha : embedState reg stk d a = d := by
    apply embedState_eq reg stk hr hs
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> simp [a, SubexpNormalizeProgram.filterState, hpayload]
    · intro i hi
      rfl
    · intro i hi
      rfl
  have hb : embedState reg stk d b = result reg stk d bits := by
    apply embedState_eq reg stk hr hs
    · intro i
      fin_cases i <;> simp [result, b, SubexpNormalizeProgram.filterState, hr.eq_iff]
    · intro i
      fin_cases i <;> simp [result, b, SubexpNormalizeProgram.filterState, hs.eq_iff]
    · intro i hi
      have h0 : i ≠ reg 0 := fun h => hi ⟨0, h.symm⟩
      have h1 : i ≠ reg 1 := fun h => hi ⟨1, h.symm⟩
      have h2 : i ≠ reg 2 := fun h => hi ⟨2, h.symm⟩
      simp [result, h0, h1, h2]
    · intro i hi
      have h2 : i ≠ stk 2 := fun h => hi ⟨2, h.symm⟩
      have h3 : i ≠ stk 3 := fun h => hi ⟨3, h.symm⟩
      simp [result, h2, h3]
  have htrace := SubexpNormalizeProgram.emitIfSelected_trace
    (d.regs (reg 2)) bits (d.stacks (stk 0)) (d.stacks (stk 1))
    (d.stacks (stk 2)) (d.regs (reg 0)) (d.regs (reg 1))
  have h := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram reg stk d hr hs
    (a := a) (b := b) htrace
  rw [ha, hb] at h
  exact h

end Sudoku.GreedyEmitIfSelectedCall
