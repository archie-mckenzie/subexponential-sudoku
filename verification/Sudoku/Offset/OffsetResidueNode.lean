import Sudoku.Offset.OffsetResidueModulus
import Sudoku.Offset.OffsetScalarOps
import Sudoku.Offset.OffsetJetBase

/-! Natural interpolation nodes and all differences that occur in the
Taylor calculation admit explicit inverses over any algebra receiving
the chosen small residue ring. Every inverse is a quotient on unary
integers followed by a cast and a ring subtraction. -/
namespace Sudoku.Frontier.Offset
open OffsetModuli (modulus)

namespace Node
variable {K : Type} [CommRing K] {a b u j : ℕ}

def invNat (K : Type) [CommRing K] (m n : ℕ) : K := 0 - (((m-1)/n : ℕ) : K)

def invDiff (K : Type) [CommRing K] (m a b : ℕ) : K :=
  invNat K m (a-b) - invNat K m (b-a)

theorem invNat_spec (φ : ZMod (modulus u j) →+* K) (ha : 0 < a) (hu : a ≤ u) :
    (a : K) * invNat K (modulus u j) a = 1 := by
  have hd : a ∣ modulus u j - 1 := by
    rw [modulus, Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial ha hu) _) _
  have eq : a * ((modulus u j - 1)/a) + 1 = modulus u j := by
    rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel (by unfold modulus; omega)]
  have h := congrArg (fun n : ℕ => φ (n : ZMod (modulus u j))) eq
  rw [ZMod.natCast_self, map_zero, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
  rw [invNat, mul_sub, mul_zero]
  linear_combination -h

theorem invDiff_spec (φ : ZMod (modulus u j) →+* K) (ha : a ≤ u) (hb : b ≤ u)
    (hne : b ≠ a) : ((a : K) - b) * invDiff K (modulus u j) a b = 1 := by
  have z : invNat K (modulus u j) 0 = 0 := by simp [invNat]
  rw [invDiff]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, z, sub_zero, ← Nat.cast_sub h.le]
    exact invNat_spec φ (Nat.sub_pos_of_lt h) ((Nat.sub_le ..).trans ha)
  · rw [Nat.sub_eq_zero_of_le h.le, z, zero_sub, mul_neg, ← neg_mul, neg_sub,
      ← Nat.cast_sub h.le]
    exact invNat_spec φ (Nat.sub_pos_of_lt h) ((Nat.sub_le ..).trans hb)

end Node

namespace Scalar
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K) {m a b : ι → ℕ}

theorem natCast (ha : Fast B x (fun i => unary (a i))) :
    r.Has (fun i => (a i : K i)) := by
  have h := extendFin ha
  exact (r.sum (fun i (_ : Fin (a i)) => 1) ha
    (h.fst.trans (r.one.reindex Sigma.fst))).congr fun i => by simp

theorem invNat (hm : Fast B x (fun i => unary (m i))) (ha : Fast B x (fun i => unary (a i))) :
    r.Has (fun i => Node.invNat (K i) (m i) (a i)) :=
  r.sub r.zero (r.natCast ((hm.sub (.const hm.1 (unary 1))).div ha))

theorem invDiff (hm : Fast B x (fun i => unary (m i))) (ha : Fast B x (fun i => unary (a i)))
    (hb : Fast B x (fun i => unary (b i))) :
    r.Has (fun i => Node.invDiff (K i) (m i) (a i) (b i)) :=
  r.sub (r.invNat hm (ha.sub hb)) (r.invNat hm (hb.sub ha))

end Scalar
end Sudoku.Frontier.Offset
