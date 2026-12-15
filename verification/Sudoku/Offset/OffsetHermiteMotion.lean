import Sudoku.Offset.OffsetResidueNode
import Sudoku.Offset.OffsetJet

/-! The linear motion preserves the parent at the origin and removes
the requested bit at the corresponding Taylor point. Its evaluation
uses a fixed composition of scalar and Taylor-array operations. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets
noncomputable section

section Motion
variable {K : Type} [CommRing K] {u j v : ℕ}

def motion (m : ℕ) (i : Fin v) (a : K) : K[X] :=
  C a * (1 - X * C (Node.invNat K m (i.val + 1)))

theorem motion_deg (m : ℕ) (i : Fin v) (a : K) :
    (motion m i a).natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_mul_C_le _ _).trans ?_))
  · simp
  · exact natDegree_X_le

theorem motion_zero (m : ℕ) (i : Fin v) (a : K) :
    (motion m i a).eval 0 = a := by
  rw [motion, eval_mul, eval_C, eval_sub, eval_one, eval_mul, eval_X,
    zero_mul, sub_zero, mul_one]

theorem motion_first (φ : ZMod (OffsetModuli.modulus u j) →+* K) (hv : v ≤ u)
    (H : ℕ) (i : Fin v) (a : K) :
    eps K H ∣ jet H ((i.val + 1 : ℕ) : K) (motion (OffsetModuli.modulus u j) i a) := by
  let z := Node.invNat K (OffsetModuli.modulus u j) (i.val + 1)
  have hx : ((i.val + 1 : ℕ) : K) * z = 1 :=
    Node.invNat_spec φ (Nat.succ_pos _) (i.isLt.trans_le hv)
  have he : motion (OffsetModuli.modulus u j) i a =
      C a * (-(X - C ((i.val + 1 : ℕ) : K)) * C z) := by
    change C a * (1 - X * C z) = _
    rw [neg_mul, sub_mul, ← map_mul, hx, map_one, neg_sub]
  rw [he, map_mul, map_mul, map_neg, jet_movement]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _) _

end Motion

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K) {v H m : ι → ℕ} {a : ∀ i, K i} {j k : ∀ i, Fin (v i)}

theorem motion_fast (hm : Fast B x (fun i => unary (m i)))
    (hH : Fast B x (fun i => unary (H i)))
    (hj : Fast B x (fun i => unary (j i).val)) (hk : Fast B x (fun i => unary (k i).val))
    (ha : r.Has a) :
    (r.jet hH).Has (fun i => jet (H i) (((k i).val + 1 : ℕ) : K i)
      (motion (m i) (j i) (a i))) := by
  let s := r.jet hH
  have one := Fast.const hm.1 (unary 1)
  have t := r.natCast (hk.add one)
  have inv := r.invNat hm (hj.add one)
  have u := s.add (r.eps hH) (r.lift hH t)
  have q := s.mul u (r.lift hH inv)
  have p := s.sub (a := fun _ => 1) s.one q
  refine (s.mul (r.lift hH ha) p).congr ?_
  intro i
  simp only [s, motion, map_mul, map_sub, map_one, jet_X, jet_C]

end
end Sudoku.Frontier.Offset.Hermite
