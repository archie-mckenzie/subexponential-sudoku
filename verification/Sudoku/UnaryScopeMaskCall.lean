import Sudoku.UnaryScopeMaskSudoku
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
A measured unary-offset mask call with abstract caller ports. The public
endpoint uses ordinary stack updates, allowing concrete callers to avoid
reducing a finite `Function.extend` construction in their state equations.
-/

namespace Sudoku.UnaryScopeMaskCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

/-- The forward mask replaces the width word; all nine other assigned
stacks are consumed or restored. Unassigned caller stacks are preserved. -/
def resultStacks {S : ℕ} (stk : Fin 10 → Fin S) (word : List Bool)
    (old : Fin S → List Bool) : Fin S → List Bool :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update old (stk 0) word)
                    (stk 1) [])
                  (stk 2) [])
                (stk 3) [])
              (stk 4) [])
            (stk 5) [])
          (stk 6) [])
        (stk 7) [])
      (stk 8) [])
    (stk 9) []

/-- The fixed call includes unary-pulse preparation, the mask scan, and its
compiled return instruction. Both code and port maps are independent of the
input width and candidate coordinates. -/
theorem eval {b R S : ℕ} (reg : Fin 6 → Fin R) (stk : Fin 10 → Fin S)
    (hreg : Function.Injective reg) (hstk : Function.Injective stk)
    (base : State R S) (candidate : Candidate b)
    (hinput : ∀ i, base.stacks (stk i) =
      (UnaryScopeMaskProgram.sudokuInput (base.regs ∘ reg) candidate).stacks i) :
    ∃ t ≤ 100 * (4 * b ^ 4 + 1) + 1, ∃ out : State R S,
      Eval (.call (ProgramLinking.liftProgram
        (compiled UnaryScopeMaskProgram.command (0 : Fin 10) 0) reg stk)) t base out ∧
      out.stacks = resultStacks stk (InputIndices.mask candidate) base.stacks := by
  obtain ⟨t, ht, rf, he⟩ :=
    UnaryScopeMaskProgram.sudoku_eval (base.regs ∘ reg) candidate
  let smallIn : State 6 10 :=
    UnaryScopeMaskProgram.sudokuInput (base.regs ∘ reg) candidate
  let smallOut : State 6 10 :=
    UnaryScopeMaskProgram.data rf (InputIndices.mask candidate) [] [] [] [] [] [] [] [] []
  have htrace : Trace (compiled UnaryScopeMaskProgram.command (0 : Fin 10) 0) (t + 1)
      (smallIn.withPC (some (compiled UnaryScopeMaskProgram.command (0 : Fin 10) 0).entry))
      (smallOut.withPC none) := compiled_halt_trace he (0 : Fin 10) 0
  have hstart : embedState reg stk base smallIn = base := by
    apply embedState_eq reg stk hreg hstk
    · intro i; rfl
    · exact hinput
    · intro j hj; rfl
    · intro j hj; rfl
  have hcall := eval_call_lifted
    (compiled UnaryScopeMaskProgram.command (0 : Fin 10) 0) reg stk base
    hreg hstk (a := smallIn) (b := smallOut) htrace
  rw [hstart] at hcall
  refine ⟨t + 1, by omega, embedState reg stk base smallOut, hcall, ?_⟩
  funext j
  by_cases hj : ∃ i, stk i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [embedState_stack reg stk base smallOut hstk i]
    fin_cases i <;> simp [smallOut, UnaryScopeMaskProgram.data, resultStacks, hstk.eq_iff]
  · rw [embedState_stack_frame reg stk base smallOut j hj]
    have hne (i : Fin 10) : j ≠ stk i := fun h => hj ⟨i, h.symm⟩
    simp [resultStacks, hne]

end Sudoku.UnaryScopeMaskCall
