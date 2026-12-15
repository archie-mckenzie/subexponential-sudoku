import Sudoku.Offset.SimplexJetArrays

/-! Hermite interpolation by division by each complementary nodal factor
inside its own Taylor ring. Only scalar differences need inverses. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets SimplexJetArrays
noncomputable section

variable {K : Type} [CommRing K] {v : ℕ}

def block (t : Fin v → K) (H : ℕ) (i : Fin v) : K[X] :=
  ∏ j, if j = i then 1 else (X - C (t j)) ^ H

def factor (H : ℕ) (a : K) : Jet K H :=
  let c := algebraMap K (Jet K H) a
  c * ∑ j : Fin H, (0 - eps K H * c) ^ j.val

def weight (_t : Fin v → K) (H : ℕ) (inv : Fin v → Fin v → K)
    (i : Fin v) (z : Jet K H) : Jet K H :=
  z * ∏ j, if j = i then 1 else factor H (inv i j) ^ H

def result (t : Fin v → K) (H : ℕ) (inv : Fin v → Fin v → K)
    (z : Fin v → Jet K H) : K :=
  ∑ i, (block t H i).eval 0 *
    ∑ j : Fin H, pack (weight t H inv i (z i)) j * (0 - t i)^j.val

end
end Sudoku.Frontier.Offset.Hermite
