import Sudoku.Offset.SimplexCallLift
import Sudoku.Offset.SimplexJets

/-! Restore the previous call at zero. At a node the ordinary shear
vanishes to first order, and the mismatch of the translation vanishes to
the full prescribed order. -/
namespace Sudoku.Frontier.SimplexCall
open Polynomial SimplexJets SimplexTaperHermite
open scoped Classical
noncomputable section

variable {K P F : Type} {u h R : ℕ} [CommRing K] [Algebra ℚ K]

def point (i : Fin u) : ℚ := (i.val : ℚ) + 1

theorem point_ne (i : Fin u) : point i ≠ 0 := by unfold point; positivity

theorem point_inj : Function.Injective (@point u) := by
  intro i j e
  exact Fin.ext (by exact_mod_cast add_right_cancel e : i.val = j.val)

def Data.motion (d : Data K P F u h) (i : Fin u) : K[X] :=
  C (d.a i) * (1 - X * C (algebraMap ℚ K (point i)⁻¹))

def Data.slide (d : Data K P F u h) (R : ℕ) (t : P) (j : Fin h) : K[X] :=
  varying (fun i : {i // d.g i = j} => point i.val) R
    (fun i => d.v t i.val) (d.w t j)

variable (d : Data K P F u h)

theorem Data.motion_deg (i : Fin u) : (d.motion i).natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_mul_C_le _ _).trans ?_))
  · simp
  · exact natDegree_X_le

theorem Data.motion_zero (i : Fin u) : (d.motion i).eval 0 = d.a i := by
  rw [motion,eval_mul,eval_C,eval_sub,eval_one,eval_mul,eval_X,zero_mul,sub_zero,mul_one]

theorem Data.slide_spec (hr : 0 < R) (t : P) (j : Fin h) :
    (d.slide R t j).natDegree ≤ R * Fintype.card {i // d.g i = j} ∧
    (d.slide R t j).eval 0 = d.w t j ∧
    ∀ i : {i // d.g i = j},
      (X - C (algebraMap ℚ K (point i.val))) ^ R ∣ d.slide R t j - C (d.v t i.val) :=
  varying_spec _ (point_inj.comp Subtype.val_injective) (fun _ => point_ne _) hr _ _

def atPoint (K : Type) [CommRing K] [Algebra ℚ K] (H : ℕ) (i : Fin u) :
    K[X] →+* Jet K H :=
  (jet H (algebraMap ℚ K (point i))).toRingHom

theorem Data.motion_first (H : ℕ) (i : Fin u) : eps K H ∣ atPoint K H i (d.motion i) := by
  let t := algebraMap ℚ K (point i)
  let a := algebraMap ℚ K (point i)⁻¹
  have hx : t * a = 1 := by
    unfold t a
    rw [← map_mul, mul_inv_cancel₀ (point_ne _), map_one]
  have eq : d.motion i = C (d.a i) * (-(X-C t) * C a) := by
    change C (d.a i) * (1 - X * C a) = _
    rw [neg_mul, sub_mul, ← map_mul, hx, map_one, neg_sub]
  rw [eq]
  change eps K H ∣ jet H t _
  rw [map_mul, map_mul, map_neg, jet_movement]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _) _

theorem Data.slide_flat (hr : 0 < R) (H : ℕ) (i : Fin u) (t : P) :
    eps K H ^ R ∣ atPoint K H i (C (d.v t i)) - atPoint K H i (d.slide R t (d.g i)) := by
  let x : {j // d.g j = d.g i} := ⟨i,rfl⟩
  have hdiv := (d.slide_spec hr t (d.g i)).2.2 x
  have hmap := _root_.map_dvd (atPoint K H i) (dvd_neg.mpr hdiv)
  rw [neg_sub, map_sub, map_pow] at hmap
  have he : atPoint K H i (X - C (algebraMap ℚ K (point x.val))) = eps K H :=
    jet_movement H _
  rw [he] at hmap
  exact hmap

end
end Sudoku.Frontier.SimplexCall
