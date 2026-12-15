import Sudoku.Offset.OffsetModuli
import Sudoku.Offset.SimplexResidueRoot
import Sudoku.Offset.SimplexResidueMarkers

/-! Decision by small-modulus evaluations of the same two-marker join.
Only the modulus is changed between calls. All layouts, markers and
catalogues can be reused. The integer polynomial only specifies the result. -/
namespace Sudoku.Frontier.OffsetModuli
open Finset Polynomial SimplexJets SimplexCall SimplexResidueRoot ThirdDigitJoin
open SimplexBandCatalog SimplexCallRoot
open SimplexResidueMarkers (widths cut cut_coeff)
open SimplexTaperShellPoly (Key)
open scoped Classical
noncomputable section

abbrev Scalar (u j p s : ℕ) :=
  Jet (Jet (ZMod (modulus u j)) (s+1)) (p+1)

def reduce (u j p s : ℕ) : ℤ[X][X] →+* Scalar u j p s :=
  cut (cut (Int.castRingHom (ZMod (modulus u j))) s) p

variable {u j p s i l : ℕ}

def extract (v : Scalar u j p s) (i l : ℕ) : ZMod (modulus u j) :=
  SimplexJets.coeff (SimplexJets.coeff v i) l

theorem extract_eq (f : ℤ[X][X]) (n : ℕ) (hi : i ≤ p) (hl : l ≤ s)
    (h : ((toQ f).coeff i).coeff l = (n : ℚ)) :
    extract (reduce u j p s f) i l = (n : ZMod (modulus u j)) := by
  change (((f.map (mapRingHom (Int.castRingHom ℚ))).coeff i).coeff l) = (n : ℚ) at h
  rw [coeff_map] at h
  change ((f.coeff i).map (Int.castRingHom ℚ)).coeff l = (n : ℚ) at h
  rw [coeff_map] at h
  change (((f.coeff i).coeff l : ℤ) : ℚ) = (n : ℚ) at h
  have hz : (f.coeff i).coeff l = (n : ℤ) := by exact_mod_cast h
  rw [extract,reduce,cut_coeff _ _ hi,cut_coeff _ _ hl,hz,map_natCast]

variable {b h S J K B H : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    {board : Board b} {R U E M : Finset (Candidate b)}
    {d : SimplexOffset.Routing (Cell b ⊕ P) (Key h S J) u K B H}

abbrev primary (N u : ℕ) := N*u
abbrev secondary (N K : ℕ) := 2*(N*(9*K^2))

def marker (N : ℕ) (prep : d.Prepared E) (z : Catalog board R U E M u)
    (g : Fin u → Fin h) (r j : ℕ) : ZMod (modulus u j) :=
  let φ := reduce u j (primary N u) (secondary N K)
  let root := start prep z g r φ
  extract (SimplexCall.join (W := SimplexCallRoot.pool z) root.1.active root.2.1
    root.2.2.val root.2.2.val) (∑ i, d.primary i) (2*∑ i, d.secondary i)

theorem marker_eq {N : ℕ} (size : Fintype.card (Cell b ⊕ P) = N)
    (prep : d.Prepared E) (z : Catalog board R U E M u)
    (g : Fin u → Fin h) (r j : ℕ) :
    marker N prep z g r j =
      ((univ.filter (fun f => Joint board R U f ∧ candidateSet f ⊆ E ∩ M)).card :
        ZMod (modulus u j)) := by
  let φ := reduce u j (primary N u) (secondary N K)
  have eq := (start prep z g r φ).2.2.property.2.2
  unfold marker
  dsimp only
  rw [← eq]
  apply extract_eq _ _ (widths d size).1 (widths d size).2
  rw [toQ_total prep g]
  exact d.count board R U E (prep.covers board R U) M

theorem joint_iff {N : ℕ} (size : Fintype.card (Cell b ⊕ P) = N)
    (prep : d.Prepared E) (z : Catalog board R U E M u)
    (g : Fin u → Fin h) (r : ℕ) :
    (∃ f, Joint board R U f ∧ candidateSet f ⊆ E ∩ M) ↔
      ∃ j : Fin (b^6+1), marker N prep z g r j.val ≠ 0 := by
  let A := univ.filter (fun f => Joint board R U f ∧ candidateSet f ⊆ E ∩ M)
  have left : (∃ f, Joint board R U f ∧ candidateSet f ⊆ E ∩ M) ↔ A.card ≠ 0 := by
    rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
    simp [A, Finset.Nonempty]
  rw [left,detect u b _ (completion_bound A)]
  exact exists_congr fun j => by rw [marker_eq size prep z g r j.val]

end
end Sudoku.Frontier.OffsetModuli
