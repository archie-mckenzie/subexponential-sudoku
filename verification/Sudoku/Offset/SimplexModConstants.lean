import Sudoku.Offset.SimplexModReduce
import Sudoku.Offset.SimplexModHermite
import Sudoku.Offset.SimplexModulus
import Sudoku.Offset.SimplexJets

/-!
A single composite modulus for the interpolation constants.
A node and each difference between distinct nodes have unit residues.
The lifted Hermite polynomials reduce by monic division, with no
inversion of a jet factorial.
-/
namespace Sudoku.Frontier.SimplexModConstants

open Finset Polynomial SimplexModReduce SimplexModulus
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {u b : ℕ} {t : I → ℚ}

/-- The condition also applies to any subset or relabeling of the nodes. -/
def Nodes (u : ℕ) (t : I → ℚ) : Prop :=
  ∀ i, ∃ n : ℕ, 0 < n ∧ n ≤ u ∧ t i = n

omit [Fintype I] in
theorem Nodes.comp {J : Type} (h : Nodes u t) (f : J → I) : Nodes u (t ∘ f) :=
  fun j => h (f j)

omit [Fintype I] in
theorem consecutive : Nodes u (fun i : Fin u => (i.val : ℚ) + 1) :=
  fun i => ⟨i.val+1,by omega,i.isLt,by push_cast; rfl⟩

local notation "D" => domain (modulus u b)

omit [Fintype I] in
theorem Nodes.mem (h : Nodes u t) (b : ℕ) (i : I) : t i ∈ domain (modulus u b) := by
  obtain ⟨n,_,_,e⟩ := h i
  rw [e]
  exact ⟨n,n,1,by decide,by simp,by simp,by simp⟩

omit [Fintype I] in
theorem Nodes.inv (h : Nodes u t) (b : ℕ) (i : I) : (t i)⁻¹ ∈ domain (modulus u b) := by
  obtain ⟨n,hn,le,e⟩ := h i
  rw [e]
  exact inv_factorial (unit u b) hn le

theorem Nodes.difference (h : Nodes u t) (b : ℕ) :
    ∀ i ∈ univ.image t, ∀ j ∈ univ.image t, i ≠ j →
      (i-j)⁻¹ ∈ domain (modulus u b) := by
  intro x hx y hy hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨a,_,ha,e⟩ := h i
  obtain ⟨c,_,hc,f⟩ := h j
  rw [e,f] at hn ⊢
  exact inv_delta (unit u b) ha hc (by exact_mod_cast hn)

variable (b)

theorem Nodes.lift (h : Nodes u t) (R : ℕ) (a : ℚ → ℚ[X])
    (ha : ∀ i, ∃ p : Polynomial D, p.map (D).subtype = a (t i)) :
    ∃ p : Polynomial D, p.map (D).subtype = WalshHermite.interp (univ.image t) R a := by
  apply SimplexModHermite.interp _ _ _ _ _ (h.difference b)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ha i
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.mem b i

theorem Nodes.basis (h : Nodes u t) (R : ℕ) (i : I) :
    ∃ p : Polynomial D, p.map (D).subtype = SimplexTaperHermite.basis t R i := by
  unfold SimplexTaperHermite.basis
  refine h.lift b _ _ fun j => ?_
  split
  · exact ⟨1,Polynomial.map_one _⟩
  · exact ⟨0,Polynomial.map_zero _⟩

theorem Nodes.reset (h : Nodes u t) (R : ℕ) :
    ∃ p : Polynomial D, p.map (D).subtype = SimplexTaperHermite.reset t R := by
  have e : (eval 0 (SimplexTaperHermite.vanish t R))⁻¹ ∈ D := by
    simp only [SimplexTaperHermite.vanish, WalshHermite.pointPower, eval_prod, eval_pow,
      eval_sub,eval_X,eval_C,zero_sub,← prod_inv_distrib,← inv_pow,inv_neg]
    exact (D).prod_mem fun i _ => (D).pow_mem ((D).neg_mem (h.inv b i)) _
  let v : Polynomial D := ∏ i, (X - C (⟨t i,h.mem b i⟩ : D)) ^ R
  have hv : v.map (D).subtype = SimplexTaperHermite.vanish t R := by
    simp [v, Polynomial.map_prod, SimplexTaperHermite.vanish, WalshHermite.pointPower]
  refine ⟨v * C (⟨_,e⟩ : D),?_⟩
  rw [Polynomial.map_mul,hv,Polynomial.map_C]
  rfl

theorem Nodes.kernel (h : Nodes u t) (H : ℕ) (i : I) (j : ℕ) :
    ∃ p : Polynomial D, p.map (D).subtype = SimplexJets.kernel t H i j := by
  unfold SimplexJets.kernel
  refine h.lift b _ _ fun k => ?_
  split
  · exact ⟨(X - C (⟨t i,h.mem b i⟩ : D)) ^ j,by simp⟩
  · exact ⟨0,Polynomial.map_zero _⟩

theorem Nodes.reconstruction_weight (h : Nodes u t) (H : ℕ) (i : I) (j : ℕ) :
    eval 0 (SimplexJets.kernel t H i j) ∈ D := by
  obtain ⟨p,hp⟩ := h.kernel b H i j
  rw [← hp, ← coeff_zero_eq_eval_zero, coeff_map]
  exact (p.coeff 0).property

private theorem coeff_mem {S : Subring ℚ} {p : ℚ[X]}
    (h : ∃ q : Polynomial S, q.map S.subtype = p) (n : ℕ) :
    p.coeff n ∈ S := by
  obtain ⟨q,rfl⟩ := h
  rw [coeff_map]
  exact (q.coeff n).property

theorem Nodes.all_constants (h : Nodes u t) (R H : ℕ) :
    (∀ i, t i ∈ D ∧ (t i)⁻¹ ∈ D) ∧
    (∀ n, (SimplexTaperHermite.reset t R).coeff n ∈ D) ∧
    (∀ i n, (SimplexTaperHermite.basis t R i).coeff n ∈ D) ∧
    (∀ i j, eval 0 (SimplexJets.kernel t H i j) ∈ D) :=
  ⟨fun i => ⟨h.mem b i,h.inv b i⟩,coeff_mem (h.reset b R),
    fun i => coeff_mem (h.basis b R i),h.reconstruction_weight b H⟩

end
end Sudoku.Frontier.SimplexModConstants
