import Sudoku.Offset.SimplexOffsetMarkers
import Sudoku.Offset.SimplexSizeTower
import Sudoku.Offset.SimplexModulus

/-! Finite marker rings. We can reduce the integer polynomial before
the contraction and still read the exact natural completion count. -/

namespace Sudoku.Frontier.SimplexResidueMarkers

open Finset Polynomial SimplexModulus SimplexJets SimplexOffset
noncomputable section

abbrev Ring (u b primary secondary : ℕ) :=
  Jet (Jet (ZMod (modulus u b)) (secondary+1)) (primary+1)

def cast (u b primary secondary : ℕ) :
    ZMod (modulus u b) →+* Ring u b primary secondary :=
  (algebraMap (Jet (ZMod (modulus u b)) (secondary+1)) (Ring u b primary secondary)).comp
    (algebraMap (ZMod (modulus u b)) (Jet (ZMod (modulus u b)) (secondary+1)))

def cut {A D : Type*} [CommRing A] [CommRing D] (φ : A →+* D) (h : ℕ) :
    A[X] →+* Jet D (h+1) :=
  (jet (h+1) (0 : D)).toRingHom.comp (mapRingHom φ)

theorem cut_coeff {A D : Type*} [CommRing A] [CommRing D] (φ : A →+* D)
    {h i : ℕ} (f : A[X]) (hi : i ≤ h) :
    SimplexJets.coeff (cut φ h f) i = φ (f.coeff i) := by
  change SimplexJets.coeff (jet (h+1) 0 (f.map φ)) i = _
  rw [coeff_jet _ _ (Nat.lt_succ_of_le hi),taylor_zero,coeff_map]

def reduce (u b primary secondary : ℕ) : ℤ[X][X] →+* Ring u b primary secondary :=
  cut (cut (Int.castRingHom (ZMod (modulus u b))) secondary) primary

variable {u b primary secondary i j : ℕ}

def read (z : Ring u b primary secondary) (i j : ℕ) : ℕ :=
  (SimplexJets.coeff (SimplexJets.coeff z i) j).val

theorem read_nat (f : ℤ[X][X]) (n : ℕ) (hi : i ≤ primary) (hj : j ≤ secondary)
    (hn : n ≤ (b^2+1)^(b^4))
    (h : (((mapRingHom (mapRingHom (Int.castRingHom ℚ))) f).coeff i).coeff j = (n : ℚ)) :
    read (reduce u b primary secondary f) i j = n := by
  change (((f.map (mapRingHom (Int.castRingHom ℚ))).coeff i).coeff j) = (n : ℚ) at h
  rw [coeff_map] at h
  change ((f.coeff i).map (Int.castRingHom ℚ)).coeff j = (n : ℚ) at h
  rw [coeff_map] at h
  change (((f.coeff i).coeff j : ℤ) : ℚ) = (n : ℚ) at h
  have hz : (f.coeff i).coeff j = (n : ℤ) := by exact_mod_cast h
  have lt : n < modulus u b := Nat.lt_succ_of_le
    (hn.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))
  rw [read,reduce,cut_coeff _ _ hi,cut_coeff _ _ hj,hz,map_natCast,
    ZMod.val_natCast_of_lt lt]

theorem read_count (f : ℤ[X][X]) (S : Finset (Completion b)) (hi : i ≤ primary)
    (hj : j ≤ secondary)
    (h : (((mapRingHom (mapRingHom (Int.castRingHom ℚ))) f).coeff i).coeff j = (S.card : ℚ)) :
    read (reduce u b primary secondary f) i j = S.card := by
  refine read_nat f S.card hi hj (S.card_le_univ.trans ?_) h
  change Fintype.card (Cell b → Coord b) ≤ _
  rw [Fintype.card_fun,card_cell,card_coord]
  exact Nat.pow_le_pow_left (Nat.le_succ _) _

variable {T A : Type} [Fintype T] {K B H N : ℕ}

theorem widths (d : Routing T A u K B H) (size : Fintype.card T = N) :
    (∑ t, d.primary t) ≤ N*u ∧ (2*∑ t, d.secondary t) ≤ 2*(N*(9*K^2)) := by
  constructor
  · calc
      _ ≤ ∑ _t : T, u := sum_le_sum fun t _ => d.primary_bound t
      _ = _ := by simp [size]
  · apply Nat.mul_le_mul_left
    calc
      _ ≤ ∑ _t : T, 9*K^2 := sum_le_sum fun t _ =>
        (d.secondary_bound t).trans (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by simp [size]

theorem read_routing (d : Routing T A u K B H) (size : Fintype.card T = N)
    (f : ℤ[X][X]) (S : Finset (Completion b))
    (h : (((mapRingHom (mapRingHom (Int.castRingHom ℚ))) f).coeff
      (∑ t, d.primary t)).coeff (2*∑ t, d.secondary t) = (S.card : ℚ)) :
    read (reduce u b (N*u) (2*(N*(9*K^2))) f)
      (∑ t, d.primary t) (2*∑ t, d.secondary t) = S.card :=
  read_count f S (widths d size).1 (widths d size).2 h

theorem size_bounds {C k : ℕ} (a : SimplexSize.Large C k)
    (lo : 16*SimplexSize.u k ≤ b.log2) (hn : N ≤ 9*b^4) :
    N*SimplexSize.u k+1 ≤ b^16 ∧ 2*(N*(9*(SimplexSize.K C k)^2))+1 ≤ b^16 :=
  ⟨SimplexSize.primary_width lo hn,a.secondary_width lo hn⟩

end
end Sudoku.Frontier.SimplexResidueMarkers
