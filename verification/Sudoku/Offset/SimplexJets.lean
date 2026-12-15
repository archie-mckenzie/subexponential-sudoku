import Sudoku.Offset.SimplexTaperHermite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Taylor

/-! Finite Taylor arithmetic and rational reconstruction in a tower of
commutative rings. All nodal constants are computed over the rationals. -/
namespace Sudoku.Frontier.SimplexJets
open Finset Polynomial
open scoped Classical
noncomputable section

abbrev Jet (K : Type*) [CommRing K] (H : ℕ) := AdjoinRoot ((X : K[X]) ^ H)

def eps (K : Type*) [CommRing K] (H : ℕ) : Jet K H := AdjoinRoot.root (X ^ H)

variable {K : Type*} [CommRing K] {H : ℕ}

def jet (H : ℕ) (t : K) : K[X] →ₐ[K] Jet K H :=
  (AdjoinRoot.mkₐ (X ^ H)).comp (taylorAlgHom t)

theorem jet_apply (H : ℕ) (t : K) (f : K[X]) :
    jet H t f = AdjoinRoot.mk (X^H) (taylor t f) := rfl

theorem eps_pow (K : Type*) [CommRing K] (H : ℕ) : eps K H ^ H = 0 := by
  unfold eps AdjoinRoot.root
  rw [← map_pow, AdjoinRoot.mk_self]

theorem jet_C (H : ℕ) (t x : K) :
    jet H t (C x) = algebraMap K (Jet K H) x := by
  rw [jet_apply, taylor_C]
  rfl

theorem jet_X (H : ℕ) (t : K) :
    jet H t X = eps K H + algebraMap K (Jet K H) t := by
  rw [jet_apply, taylor_X, map_add]
  rfl

theorem jet_movement (H : ℕ) (t : K) : jet H t (X - C t) = eps K H := by
  rw [map_sub, jet_X, jet_C, add_sub_cancel_right]

theorem jet_eq_iff (H : ℕ) (t : K) (f g : K[X]) :
    jet H t f = jet H t g ↔ (X - C t)^H ∣ f - g := by
  constructor
  · intro he
    rw [jet_apply,jet_apply,AdjoinRoot.mk_eq_mk] at he
    obtain ⟨p,hp⟩ := he
    apply_fun taylor (-t) at hp
    exact ⟨taylor (-t) p, by
      simpa [taylor_mul, taylor_X_pow, taylor_taylor, sub_eq_add_neg] using hp⟩
  · rintro ⟨p,hp⟩
    rw [← sub_eq_zero, ← map_sub, hp, map_mul, map_pow, jet_movement, eps_pow, zero_mul]

def coeff (z : Jet K H) (j : ℕ) : K :=
  (AdjoinRoot.modByMonicHom (monic_X_pow H) z).coeff j

theorem coeff_mk (f : K[X]) {j : ℕ} (hj : j < H) :
    coeff (H := H) (AdjoinRoot.mk (X ^ H) f) j = f.coeff j := by
  rw [coeff, AdjoinRoot.modByMonicHom_mk]
  have e := congrArg (fun p : K[X] => p.coeff j) (modByMonic_add_div f (X^H))
  simpa only [Polynomial.coeff_add,
    (X_pow_dvd_iff.mp (dvd_mul_right (X ^ H) (f /ₘ (X ^ H))) j hj), add_zero] using e

theorem coeff_jet (t : K) (f : K[X]) {j : ℕ} (hj : j < H) :
    coeff (jet H t f) j = (taylor t f).coeff j :=
  coeff_mk _ hj

theorem coeff_add (z y : Jet K H) (j : ℕ) :
    coeff (z+y) j = coeff z j + coeff y j := by
  simp only [coeff, map_add, Polynomial.coeff_add]

theorem coeff_mul (z y : Jet K H) {j : ℕ} (hj : j < H) :
    coeff (z*y) j = ∑ k ∈ antidiagonal j, coeff z k.1 * coeff y k.2 := by
  let r : Jet K H →ₗ[K] K[X] := AdjoinRoot.modByMonicHom (monic_X_pow H)
  calc
    _ = coeff (H := H) (AdjoinRoot.mk (X^H) (r z * r y)) j := by
      rw [map_mul, AdjoinRoot.mk_leftInverse (monic_X_pow H) z,
        AdjoinRoot.mk_leftInverse (monic_X_pow H) y]
    _ = _ := (coeff_mk _ hj).trans (Polynomial.coeff_mul _ _ _)

theorem ext (z y : Jet K H) (eq : ∀ j < H, coeff z j = coeff y j) : z = y := by
  let r : Jet K H →ₗ[K] K[X] := AdjoinRoot.modByMonicHom (monic_X_pow H)
  have h : AdjoinRoot.mk (X^H) (r z) = AdjoinRoot.mk (X^H) (r y) := by
    rw [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.coeff_sub, sub_eq_zero]
    exact eq j hj
  exact (AdjoinRoot.mk_leftInverse (monic_X_pow H) z).symm.trans
    (h.trans (AdjoinRoot.mk_leftInverse (monic_X_pow H) y))

variable {I : Type} [Fintype I]

/-- Basis weight for one Taylor coefficient. -/
def kernel (t : I → ℚ) (H : ℕ) (i : I) (j : ℕ) : ℚ[X] :=
  WalshHermite.interp (univ.image t) H
    (fun r => if r = t i then (X - C (t i)) ^ j else 0)

theorem kernel_jet (t : I → ℚ) (ht : Function.Injective t) (H : ℕ)
    (i l : I) (j : ℕ) :
    jet H (t l) (kernel t H i j) = if i = l then eps ℚ H ^ j else 0 := by
  have e := (jet_eq_iff H (t l) _ _).mpr
    (WalshHermite.congruent (univ.image t) H
      (fun r => if r = t i then (X - C (t i)) ^ j else 0)
        (mem_image_of_mem _ (mem_univ l)))
  unfold kernel
  rw [e]
  by_cases h : i = l
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl, map_pow, jet_movement]
  · rw [ite_eq_right (ht.ne (Ne.symm h)), ite_eq_right h, map_zero]

theorem jet_sum (z : Jet K H) :
    (∑ j ∈ range H, algebraMap K (Jet K H) (coeff z j) * eps K H ^ j) = z := by
  let p := AdjoinRoot.modByMonicHom (monic_X_pow H) z
  calc
    _ = AdjoinRoot.mk (X^H) (∑ j ∈ range H, C (p.coeff j) * X ^ j) := by
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      rfl
    _ = AdjoinRoot.mk (X^H) p := by
      rw [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
      intro j hj
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj]
    _ = z := AdjoinRoot.mk_leftInverse (monic_X_pow H) z

theorem rational_formula (t : I → ℚ) (ht : Function.Injective t) (H : ℕ)
    (f : ℚ[X]) (hf : f.natDegree < Fintype.card I * H) :
    (∑ i, ∑ j ∈ range H, C (coeff (jet H (t i) f) j) * kernel t H i j) = f := by
  have hs : (univ.image t).card * H = Fintype.card I * H := by
    rw [card_image_of_injective _ ht, card_univ]
  have pos : 0 < (univ.image t).card * H := hs.symm ▸ (Nat.zero_le _).trans_lt hf
  apply SparseWalshRaw.uniqueFromJets (univ.image t) H _ (by rwa [hs])
  · intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    rw [← jet_eq_iff, map_sum, sum_eq_single l]
    · simp only [map_sum, map_mul, jet_C, kernel_jet t ht, ↓reduceIte, jet_sum]
    · intro i _ ine
      simp only [map_sum, map_mul, kernel_jet t ht, ite_eq_right ine, mul_zero, sum_const_zero]
    · simp
  rw [← Nat.le_sub_one_iff_lt pos]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans
    (Nat.le_sub_one_of_lt (WalshHermite.small _ _ _ pos))


variable [Algebra ℚ K]

/-- Apply a fixed rational matrix row to the coefficient arrays. -/
def reconstruct (t : I → ℚ) (H : ℕ) (z : I → Jet K H) : K :=
  ∑ i, ∑ j ∈ range H, coeff (z i) j * algebraMap ℚ K (eval 0 (kernel t H i j))

theorem reconstruct_eq (t : I → ℚ) (ht : Function.Injective t) (H : ℕ) (f : K[X])
    (hf : f.natDegree < Fintype.card I * H) :
    reconstruct t H (fun i => jet H (algebraMap ℚ K (t i)) f) = f.eval 0 := by
  refine induction_with_natDegree_le
    (fun p : K[X] => reconstruct t H (fun i => jet H (algebraMap ℚ K (t i)) p) = p.eval 0)
    f.natDegree ?_ ?_ ?_ f le_rfl
  · simp [reconstruct, coeff]
  · intro n r _ hn
    have bound : (X^n : ℚ[X]).natDegree < Fintype.card I * H := by
      rw [natDegree_X_pow]
      exact lt_of_le_of_lt hn hf
    have q := congrArg (fun p : ℚ[X] => algebraMap ℚ K (eval 0 p))
      (rational_formula t ht H (X^n) bound)
    simp only [eval_finsetSum, eval_mul, eval_C, map_sum, map_mul, eval_pow, eval_X,
      map_pow, map_zero] at q
    rw [eval_mul, eval_C, eval_pow, eval_X, ← q]
    unfold reconstruct
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [coeff_jet _ _ (mem_range.mp hj), ← map_pow (jet H (t i)), coeff_jet _ _ (mem_range.mp hj),
      taylor_mul, taylor_C, Polynomial.coeff_C_mul, ← coeff_map, map_taylor,
      Polynomial.map_pow, Polynomial.map_X, mul_assoc]
  · intro p q _ _ hp hq
    simp only [reconstruct, map_add, coeff_add, add_mul, sum_add_distrib, eval_add] at *
    rw [hp,hq]

end
end Sudoku.Frontier.SimplexJets
