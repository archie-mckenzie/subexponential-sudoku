import Mathlib

/-! Arithmetic order of Boolean words, with coordinate zero least significant. -/
namespace Sudoku.Frontier.Offset.Kernel

def wordEquiv (u : ℕ) : Fin (2^u) ≃ (Fin u → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

@[simp] theorem wordEquiv_apply {u : ℕ} (i : Fin (2^u)) (j : Fin u) :
    wordEquiv u i j = decide (((finFunctionFinEquiv.symm i) j).val = 1) := by
  change ((finFunctionFinEquiv.symm i) j == 1) = _
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

end Sudoku.Frontier.Offset.Kernel
