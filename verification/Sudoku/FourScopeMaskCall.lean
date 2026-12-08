import Sudoku.FourScopeMaskProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-! A measured mask-scanner call with abstract caller ports. Its endpoint
uses ordinary stack updates, so concrete callers need not reduce a finite
`Function.extend` construction while checking their state equalities. -/

namespace Sudoku.FourScopeMaskCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

def resultStacks {S : ℕ} (stk : Fin 6 → Fin S) (word : List Bool)
    (old : Fin S → List Bool) : Fin S → List Bool :=
  Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update old (stk 0) word)
      (stk 1) []) (stk 2) []) (stk 3) []) (stk 4) []) (stk 5) []

/-- The fixed scanner consumes all six assigned input stacks and leaves
the forward union word at its width port. Other caller stacks survive. -/
theorem eval {R S : ℕ} (reg : Fin 6 → Fin R) (stk : Fin 6 → Fin S)
    (hreg : Function.Injective reg) (hstk : Function.Injective stk)
    (base : State R S) (width a b c d : List Bool)
    (h0 : base.stacks (stk 0) = width) (h1 : base.stacks (stk 1) = a)
    (h2 : base.stacks (stk 2) = b) (h3 : base.stacks (stk 3) = c)
    (h4 : base.stacks (stk 4) = d) (h5 : base.stacks (stk 5) = [])
    (ha : a.length ≤ width.length) (hb : b.length ≤ width.length)
    (hc : c.length ≤ width.length) (hd : d.length ≤ width.length) :
    ∃ t ≤ 13 * width.length + 6, ∃ out : State R S,
      Eval (.call (ProgramLinking.liftProgram FourScopeMaskProgram.wordProgram reg stk))
        t base out ∧
      out.stacks = resultStacks stk (FourScopeMaskProgram.merged width.length a b c d)
        base.stacks := by
  obtain ⟨rf, t, ht, hrun⟩ := FourScopeMaskProgram.word_run
    (fun i => base.regs (reg i)) width a b c d ha hb hc hd
  let smallIn : State 6 6 :=
    ⟨fun i => base.regs (reg i), FourScopeMaskProgram.stackState width a b c d []⟩
  let smallOut : State 6 6 :=
    ⟨rf, FourScopeMaskProgram.stackState
      (FourScopeMaskProgram.merged width.length a b c d) [] [] [] [] []⟩
  have hentry : FourScopeMaskProgram.wordProgram.entry = 0 := rfl
  have htrace : Trace FourScopeMaskProgram.wordProgram t
      (smallIn.withPC (some FourScopeMaskProgram.wordProgram.entry))
      (smallOut.withPC none) := by
    simpa only [smallIn, smallOut, hentry, StructuredProgram.State.withPC] using hrun
  have hstart : embedState reg stk base smallIn = base := by
    apply embedState_eq reg stk hreg hstk
    · intro i; rfl
    · intro i
      fin_cases i
      · simpa [smallIn, FourScopeMaskProgram.stackState] using h0
      · simpa [smallIn, FourScopeMaskProgram.stackState] using h1
      · simpa [smallIn, FourScopeMaskProgram.stackState] using h2
      · simpa [smallIn, FourScopeMaskProgram.stackState] using h3
      · simpa [smallIn, FourScopeMaskProgram.stackState] using h4
      · simpa [smallIn, FourScopeMaskProgram.stackState] using h5
    · intro j hj; rfl
    · intro j hj; rfl
  have hcall := eval_call_lifted FourScopeMaskProgram.wordProgram reg stk base
    hreg hstk (a := smallIn) (b := smallOut) htrace
  rw [hstart] at hcall
  refine ⟨t, ht, embedState reg stk base smallOut, hcall, ?_⟩
  funext j
  by_cases hj : ∃ i, stk i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [embedState_stack reg stk base smallOut hstk i]
    fin_cases i <;> simp [smallOut, FourScopeMaskProgram.stackState,
      resultStacks, hstk.eq_iff]
  · rw [embedState_stack_frame reg stk base smallOut j hj]
    have hne (i : Fin 6) : j ≠ stk i := fun h => hj ⟨i, h.symm⟩
    simp [resultStacks, hne]

end Sudoku.FourScopeMaskCall
