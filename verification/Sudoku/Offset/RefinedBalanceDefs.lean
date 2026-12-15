import Sudoku.Digits.LeafRateDigits

/-! The two terms controlling the exponent at a fixed digit count, and the
scale that balances them including their powers of the iterated logarithm. -/

namespace Sudoku.Frontier.RefinedBalance

open LeafRateDigits (gain)

/-- Real comparison scale at logarithmic input size `L`. -/
noncomputable def scale (k : ℕ) (L : ℝ) : ℝ :=
  L ^ (gain k) / (Real.log L) ^ (2 * gain k)

/-- Normalized exponent at the compensated scale. -/
noncomputable def rate (k : ℕ) (L : ℝ) : ℝ :=
  (Real.log L) ^ (1 + 2 * gain k) / L ^ (gain k)

/-- Fingerprint and leaf-SAT charges per input unit for a real scale `s`. -/
noncomputable def cost (k : ℕ) (L s : ℝ) : ℝ :=
  Real.log (s + 1) / s + s ^ (3 / (k : ℝ)) * (Real.log L)^2 / Real.sqrt L

end Sudoku.Frontier.RefinedBalance
