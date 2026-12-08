import Sudoku.Digits.Compiler.Kernel
import Sudoku.Digits.Compiler.Atoms

/-! Register implementations for input lookup and finite word constants. -/

namespace Sudoku.Frontier.DigitWireLang

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

def argKernel {n : ℕ} (i : Fin n) : Kernel (.arg i) where
  command l := Atoms.copy (l.inputs i) l.dst (l.work (0 : Fin 4))
  correct l d B hw hb := by
    obtain ⟨f, he, hs⟩ := Atoms.copy_eval (l.inputs i) l.dst (l.work (0 : Fin 4))
      (l.input_ne_dst i) (l.work_ne_input _ i).symm (l.work_ne_dst _) d (hw _)
    refine ⟨_, f, he, hs, ?_⟩
    change 7 * (d.stacks (l.inputs i)).length + 5 ≤ wrap B
    nlinarith only [hb i, wrap_large B, Nat.zero_le (B^2)]

def litKernel {n : ℕ} (v : Word) : Kernel (n := n) (.lit v) where
  command l := Atoms.lit l.dst v
  correct l d B _hw _hb := by
    obtain ⟨f, he, hs⟩ := Atoms.lit_eval l.dst v d
    refine ⟨_, f, he, hs, ?_⟩
    change 2 * v.length ≤ wrap v.length
    nlinarith only [wrap_large v.length, Nat.zero_le (v.length^2)]

end Sudoku.Frontier.DigitWireLang
