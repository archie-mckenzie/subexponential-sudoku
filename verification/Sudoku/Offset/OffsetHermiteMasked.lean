import Sudoku.Offset.OffsetHermiteDefs
/-! The indicator can run over all coordinates with a filter for a single group. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets SimplexJetArrays
noncomputable section

variable {K : Type} [CommRing K] {v : ℕ}
variable (t : Fin v → K) (R : ℕ) (keep : Fin v → Bool) (inv : Fin v → Fin v → K)
  (iv val : Fin v → K)

def mblock (i : Fin v) : K[X] :=
  ∏ j, if keep j = true ∧ j ≠ i then (X - C (t j)) ^ R else 1

def mweight (i : Fin v) : Jet K R :=
  ∏ j, if keep j = true ∧ j ≠ i then factor R (inv i j) ^ R else 1

def prescribe : K[X] :=
  ∑ i, if keep i then
      mblock t R keep i * C (val i) *
        ∑ j : Fin R, C (pack (mweight R keep inv i) j) * (X - C (t i))^j.val
    else 0

def reset : K[X] :=
  ∏ j, if keep j then (1 - X * C (iv j)) ^ R else 1

def move (old : K) : K[X] :=
  let f := prescribe t R keep inv val
  f + reset R keep iv * C (old - f.eval 0)

end
end Sudoku.Frontier.Offset.Hermite
