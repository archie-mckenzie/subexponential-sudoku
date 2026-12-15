import Sudoku.Offset.SimplexTaperSize
import Sudoku.Offset.SimplexTaperKernel
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! The common boundary for monomial projection and polynomial translation. -/
namespace Sudoku.Frontier.SimplexTaperPoly
open Finset MvPolynomial SimplexTaperSize
noncomputable section

abbrev Key (h S J : ℕ) := ↥(box h S J)

variable {h S J : ℕ} {K : Type} [CommRing K]
local notation "P" => MvPolynomial (Fin h) K
local notation "B" => Key h S J

def powers (a : B) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => weight a.1 (some i))

theorem powers_injective : Function.Injective (powers (h := h) (S := S) (J := J)) := by
  intro a b hab
  apply Subtype.ext
  apply (coords h S).injective
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.symm.injective hab

theorem power_cap (a : B) (i : Fin h) : powers a i < J :=
  (mem_filter.mp a.2).2 i

theorem power_total (a : B) : ∑ i, powers a i ≤ S := ((coords h S) a.1).2

theorem power_exists (d : Fin h →₀ ℕ) (t : ∑ i, d i ≤ S) (cap : ∀ i, d i < J) :
    ∃ a : B, powers a = d := by
  let u : {x : Fin h → ℕ // ∑ i, x i ≤ S} := ⟨d,t⟩
  let a := (coords h S).symm u
  have eq : (fun i => weight a (some i)) = d := congrArg Subtype.val ((coords h S).apply_symm_apply u)
  have val (i : Fin h) : weight a (some i) = d i := congrFun eq i
  refine ⟨⟨a, mem_filter.mpr ⟨mem_univ _, fun i => (val i).trans_lt (cap i)⟩⟩, ?_⟩
  ext i
  exact val i

def embed : (B → K) →ₗ[K] P where
  toFun v := ∑ a, monomial (powers a) (v a)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' k v := by simp [smul_sum, smul_monomial]

def cut : P →ₗ[K] (B → K) where
  toFun p a := p.coeff (powers a)
  map_add' p q := by ext a; simp
  map_smul' k p := by ext a; simp

theorem section_id (v : B → K) : cut (embed v) = v := by
  funext a
  change (∑ b, monomial (powers b) (v b)).coeff (powers a) = v a
  simp [coeff_monomial, powers_injective.eq_iff]

theorem restore (p : P) (t : p.totalDegree ≤ S) (cap : ∀ i, p.degreeOf i < J) :
    embed (cut (S := S) (J := J) p) = p := by
  ext d
  by_cases has : ∃ a : B, powers a = d
  · obtain ⟨a, rfl⟩ := has
    exact congrFun (section_id (cut (S := S) (J := J) p)) a
  · have z : p.coeff d = 0 := by
      by_contra hn
      have hm := mem_support_iff.mpr hn
      have ht := (le_totalDegree hm).trans t
      rw [Finsupp.sum_fintype _ _ (by simp)] at ht
      exact has (power_exists d ht (fun i => (monomial_le_degreeOf i hm).trans_lt (cap i)))
    change (∑ b : B, monomial (powers b) (p.coeff (powers b))).coeff d = _
    rw [z, coeff_sum]
    exact sum_eq_zero fun a _ => by simp [coeff_monomial, show powers a ≠ d from fun hh => has ⟨a,hh⟩]

def shift (w : Fin h → K) : P →ₐ[K] P := aeval (fun i => X i + C (w i))

variable [Nontrivial K]

theorem translate {d : Fin h →₀ ℕ} (w : Fin h → K) (r : K) :
    (shift w (monomial d r)).totalDegree ≤ ∑ i, d i ∧
    ∀ j, (shift w (monomial d r)).degreeOf j ≤ d j := by
  unfold shift
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  change (C r * ∏ i, (X i + C (w i)) ^ d i : P).totalDegree ≤ _ ∧
    ∀ j, (C r * ∏ i, (X i + C (w i)) ^ d i : P).degreeOf j ≤ _
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    have e := totalDegree_add (X i) (C (w i))
    rw [totalDegree_X,totalDegree_C,max_eq_left (by decide)] at e
    exact (Nat.mul_le_mul_left _ e).trans_eq (Nat.mul_one _)
  · intro j
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    calc
      _ ≤ ∑ i, d i * (if j = i then 1 else 0) := by
        refine sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)
        have e := degreeOf_add_le j (X i) (C (w i))
        simpa [degreeOf_X] using e
      _ = d j := by simp


def form (c : Fin h → K) : P := ∑ i, C (c i) * X i

def mulMat (S J : ℕ) (c : Fin h → K) : Matrix (Key h S J) (Key h S J) K :=
  LinearMap.toMatrix' (cut.comp ((LinearMap.mulLeft K (form c)).comp embed))

def shiftMat (S J : ℕ) (w : Fin h → K) : Matrix (Key h S J) (Key h S J) K :=
  LinearMap.toMatrix' (cut.comp ((shift w).toLinearMap.comp embed))

theorem stable (v : B → K) (w : Fin h → K) :
    embed ((shiftMat S J w).mulVec v) = shift w (embed v) := by
  rw [shiftMat, LinearMap.toMatrix'_mulVec]
  change embed (cut (S := S) (J := J) (shift w (∑ a, monomial (powers a) (v a)))) =
    shift w (∑ a, monomial (powers a) (v a))
  rw [map_sum, map_sum, map_sum]
  refine sum_congr rfl ?_
  intro a _
  obtain ⟨t,cap⟩ := translate (d := powers a) w (v a)
  exact restore _ (t.trans (power_total a)) (fun i => (cap i).trans_lt (power_cap a i))

omit [Nontrivial K] in
theorem shift_law (c w : Fin h → K) (p : P) :
    shift w (form c * p) = form c * shift w p + (∑ i, c i*w i) • shift w p := by
  have e : shift w (form c) = form c + C (∑ i, c i * w i) := by
    simp only [form, shift, map_sum, map_mul, aeval_C, aeval_X]
    change (∑ i, C (c i) * (X i + C (w i)) : P) = _
    simp [mul_add, sum_add_distrib]
  rw [map_mul, e, add_mul, C_mul']

omit [Nontrivial K] in
theorem unit_monomial (a : B) :
    embed (Pi.single a (1 : K)) = monomial (powers a) 1 := by
  change (∑ b : B, monomial (powers b) (Pi.single a (1 : K) b)) = _
  rw [sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · simp

theorem linear_total (c : Fin h → K) : (form c).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => ?_
  exact (totalDegree_mul (C (c i)) (X i)).trans (by rw [totalDegree_C,totalDegree_X])

theorem linear_individual (c : Fin h → K) (i : Fin h) : (form c).degreeOf i ≤ 1 := by
  refine (degreeOf_sum_le i univ (fun j => C (c j) * X j)).trans (Finset.sup_le_iff.mpr fun j _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split <;> decide

set_option maxHeartbeats 700000 in
theorem interior (a : B) (ha : a.val ∉ rim h S J) (c : Fin h → K) :
    embed ((mulMat S J c).mulVec (Pi.single a 1)) = form c * embed (Pi.single a 1) := by
  have ht : (∑ i, powers a i) < S := by
    have e : weight a.1 none ≠ 0 := fun hz => ha (mem_filter.mpr ⟨a.2, .inl hz⟩)
    rw [slack] at e
    change (∑ i, weight a.1 (some i)) < S
    exact Nat.lt_of_sub_ne_zero e
  have hc (i : Fin h) : powers a i + 1 < J := by
    have e : powers a i ≠ J-1 := fun ze => ha (mem_filter.mpr ⟨a.2, .inr ⟨i,ze⟩⟩)
    have := power_cap a i
    omega
  rw [mulMat, LinearMap.toMatrix'_mulVec]
  change embed (cut (S := S) (J := J) (form c * embed (Pi.single a 1))) = _
  rw [unit_monomial]
  have dt : (monomial (powers a) (1 : K)).totalDegree ≤ ∑ i, powers a i := by
    have hh := totalDegree_monomial_le (powers a) (1 : K)
    rw [Finsupp.sum_fintype _ _ (by simp)] at hh
    exact hh
  have dc := linear_total c
  refine restore _ ((totalDegree_mul _ _).trans ?_) ?_
  · exact (Nat.add_le_add dc dt).trans (by rw [Nat.add_comm]; exact ht)
  · intro i
    have f := linear_individual c i
    refine (degreeOf_mul_le _ _ _).trans_lt ?_
    rw [degreeOf_monomial_eq _ _ (one_ne_zero : (1 : K) ≠ 0)]
    exact (Nat.add_le_add_right f _).trans_lt (by rw [Nat.add_comm]; exact hc i)

theorem zero_column (a : B) (ha : a.val ∉ rim h S J) (c w : Fin h → K) :
    (SimplexTaperKernel.defect (mulMat S J c) (shiftMat S J w) (∑ i, c i*w i)).mulVec
      (Pi.single a 1) = 0 := by
  refine SimplexTaperKernel.interior embed cut section_id (LinearMap.mulLeft K (form c))
    (shift w).toLinearMap _ _ _ ?_ (fun y => stable y w) (fun z => shift_law c w z)
    _ (interior a ha c)
  intro y
  rw [mulMat, LinearMap.toMatrix'_mulVec]
  rfl

def edge (h S J : ℕ) : Finset (Key h S J) :=
  univ.filter fun a => a.val ∈ rim h S J

theorem edge_count (h S J : ℕ) : (edge h S J).card = (rim h S J).card := by
  refine card_bij (fun a _ => a.val) (fun _ ha => (mem_filter.mp ha).2)
    (fun _ _ _ _ hab => Subtype.ext hab) ?_
  exact fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _,ha⟩, rfl⟩

theorem shared {h J q : ℕ} (hq : 1 ≤ q) (hh : 2*q ≤ h) (hJ : 2*q ≤ J)
    (expo : h^2 ≤ 2^q) :
    let S := (J-1)/q * h
    ∃ E : Finset (Key h S J), E.card * J ≤ 6 * q * Fintype.card (Key h S J) ∧
      ∀ (c w : Fin h → K) (L U : Matrix (Key h S J) (Key h S J) K)
        (i k : Key h S J),
        let D := SimplexTaperKernel.defect (mulMat S J c) (shiftMat S J w) (∑ i, c i*w i)
        (L * D * U) i k = ∑ j ∈ E, (L * D) i j * U j k := by
  intro s
  refine ⟨edge h s J, ?_, ?_⟩
  · rw [edge_count, Fintype.card_coe]
    exact (taper hq hh hJ expo).2.2.1
  · intro c w L U i k
    exact SimplexTaperKernel.boundary _ _ _ _ _ _
      (fun a ha => zero_column a (fun hm => ha (mem_filter.mpr ⟨mem_univ _,hm⟩)) c w) i k

end
end Sudoku.Frontier.SimplexTaperPoly
