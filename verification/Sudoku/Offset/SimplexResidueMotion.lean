import Sudoku.Offset.SimplexModVary
import Sudoku.Offset.SimplexCallLift
import Sudoku.Offset.SimplexSizeDefs

/-! Motion, translation and reconstruction for one level of a recursive
call. All levels, including those whose coefficients are iterated jets,
use the same composite modulus. -/
namespace Sudoku.Frontier.SimplexResidue

open Polynomial SimplexJets SimplexModulus SimplexSize
open scoped Classical
noncomputable section

variable {K P F : Type} {k b v h R : ℕ} [CommRing K]

def point (i : Fin v) : ℕ := i.val + 1

theorem point_pos (i : Fin v) : 0 < point i := Nat.succ_pos _

theorem point_inj : Function.Injective (@point v) :=
  fun _ _ e => Fin.ext (Nat.succ.inj e)

theorem point_le (hv : v ≤ u k) (i : Fin v) : point i ≤ u k :=
  Nat.le_trans i.isLt hv

def atPoint (K : Type) [CommRing K] (H : ℕ) (i : Fin v) :
    K[X] →+* Jet K H := (jet H (point i : K)).toRingHom

variable (φ : ZMod (modulus (u k) b) →+* K) (d : SimplexCall.Data K P F v h)

def extend (H : ℕ) : ZMod (modulus (u k) b) →+* Jet K H :=
  SimplexModVary.extend φ H

def motion (i : Fin v) : K[X] :=
  SimplexModVary.motion φ (point i) (d.a i)

def slide (R : ℕ) (t : P) (j : Fin h) : K[X] :=
  SimplexModVary.varying φ (fun i : {i // d.g i = j} => point i.val) R
    (fun i => d.v t i.val) (d.w t j)

theorem motion_deg (i : Fin v) : (motion φ d i).natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_mul_C_le _ _).trans ?_))
  · simp
  · exact natDegree_X_le

theorem motion_zero (i : Fin v) : (motion φ d i).eval 0 = d.a i := by
  rw [motion, SimplexModVary.motion, eval_mul, eval_C, eval_sub, eval_one, eval_mul,
    eval_X, zero_mul, sub_zero, mul_one]

theorem slide_spec (hv : v ≤ u k) (hr : 0 < R) (t : P) (j : Fin h) :
    (slide φ d R t j).natDegree ≤ R * Fintype.card {i // d.g i = j} ∧
    (slide φ d R t j).eval 0 = d.w t j ∧
    ∀ i : {i // d.g i = j},
      (X - C (point i.val : K)) ^ R ∣ slide φ d R t j - C (d.v t i.val) :=
  SimplexModVary.varying_spec φ (fun i : {i // d.g i = j} => point i.val)
    (point_inj.comp Subtype.val_injective) (fun _ => point_pos _)
    (fun _ => point_le hv _) hr _ _

theorem motion_first (hv : v ≤ u k) (H : ℕ) (i : Fin v) :
    eps K H ∣ atPoint K H i (motion φ d i) :=
  SimplexModVary.first φ (point_pos i) (point_le hv i) (d.a i) H

theorem slide_flat (hv : v ≤ u k) (hr : 0 < R) (H : ℕ) (i : Fin v) (t : P) :
    eps K H ^ R ∣ atPoint K H i (C (d.v t i)) - atPoint K H i (slide φ d R t (d.g i)) :=
  SimplexModVary.flat φ (fun j : {j // d.g j = d.g i} => point j.val)
    (point_inj.comp Subtype.val_injective) (fun _ => point_pos _)
    (fun _ => point_le hv _) hr (fun j => d.v t j.val) (d.w t (d.g i)) H ⟨i,rfl⟩

def reconstruct (H : ℕ) (f : Fin v → Jet K H) : K :=
  SimplexModReconstruct.reconstruct φ point H f

theorem reconstruct_eq (hv : v ≤ u k) (H : ℕ) (f : K[X]) (hf : f.natDegree < v * H) :
    reconstruct φ H (fun i : Fin v => atPoint K H i f) = f.eval 0 :=
  SimplexModReconstruct.reconstruct_eq φ point point_inj (point_le hv) H f
    (by rwa [Fintype.card_fin])

end
end Sudoku.Frontier.SimplexResidue
