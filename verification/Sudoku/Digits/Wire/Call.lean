import Sudoku.Digits.Wire.CallKernel
import Sudoku.Digits.Wire.CallSize
import Sudoku.Digits.Compiler.Compile

/-! One uniform finite program runs a two-argument word expression on
the decoded block side and the original forward placement mask. -/
namespace Sudoku.Frontier.DigitWireCall

open OAI.Algorithms.SubexponentialSAT BitProgram DigitWireLang

theorem source (body : Expr 2) :
    ∃ r s l, ∃ p : Program r s l, ∃ C d : ℕ, ∀ b (bits : Word), bits.length = b^6 →
      ∃ t, ∃ f : StructuredProgram.State r s,
        Trace p t (initial p bits) (f.withPC none) ∧
        f.stacks p.outputStack = body.eval (args b bits) ∧ t ≤ C * (b+1)^d := by
  obtain ⟨C,d,bound⟩ := budget_side (withSide body)
  refine ⟨2,_,_,program (withSide body).kernel,C,d,?_⟩
  intro b bits h
  obtain ⟨t,f,ht,hout,dt⟩ := kernel_trace (withSide body).kernel bits
  refine ⟨t,f,ht,hout.trans (withSide_eval body bits b h),?_⟩
  rw [h] at dt
  exact dt.trans (bound b)

end Sudoku.Frontier.DigitWireCall
