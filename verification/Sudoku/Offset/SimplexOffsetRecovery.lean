import Sudoku.Offset.SimplexTaperRecovery

/-! Deterministic extraction with independent Hamming and offset markers.
The former removes all changes to the word. After that extraction each
column contributes a known power of the second marker. The constant
terms left after factoring them out form a signed incidence matrix. -/

namespace Sudoku.Frontier.SimplexOffsetRecovery
open Finset Polynomial CauchyJoin ThirdDigitJoin SharedColumnJoin
open SimplexTaperRecovery (mass padded padded_iff)
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The secondary weight comparison is needed only for entries attaining
the primary weight of the request. -/
structure Triangular (k t : I → ℕ) (v : I → I) (M : Matrix I I ℚ[X]) : Prop where
  diag : ∀ i, ∃ a : ℚ, a ^ 2 = 1 ∧ M i (v i) = Polynomial.monomial (t (v i)) a
  below : ∀ i j, M i j ≠ 0 → k j ≤ k (v i)
  strict : ∀ i j, M i j ≠ 0 → k j = k (v i) → j ≠ v i →
    ∃ (d : ℕ) (a : ℚ), t j < d ∧ M i j = Polynomial.monomial d a

variable {k t : I → ℕ} {v : I → I} {M : Matrix I I ℚ[X]}

/-- At matching total primary weight only the tied entries matter. -/
theorem trim (tri : Triangular k t v M) (hm : mass k v = ∑ i, k i) :
    M.det = (Matrix.of fun i j => if k j = k (v i) then M i j else 0).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases hit : ∀ j, k j = k (v (σ j))
  · apply prod_congr rfl
    intro j _
    simp [hit j]
  push Not at hit
  obtain ⟨l, hl⟩ := hit
  have hz : ∃ j, M (σ j) j = 0 := by
    by_contra! hn
    have le (j : I) : k j ≤ k (v (σ j)) := tri.below _ _ (hn j)
    have lt : (∑ j, k j) < ∑ j, k (v (σ j)) :=
      sum_lt_sum (fun j _ => le j) ⟨l, mem_univ _, lt_of_le_of_ne (le l) hl⟩
    exact lt.ne ((Equiv.sum_comp σ (fun i => k (v i))).trans hm).symm
  obtain ⟨j, hj⟩ := hz
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj]
  symm
  apply prod_eq_zero (mem_univ l)
  simp [hl]

omit [Fintype I] in
/-- Strip the secondary column weight. The remaining constant on a
nonrequested entry is zero even if the primary comparison was a tie. -/
theorem factor_entry (tri : Triangular k t v M) (i j : I) (a : ℚ)
    (ha : M i (v i) = monomial (t (v i)) a) :
    ∃ q : ℚ[X], (if k j = k (v i) then M i j else 0) = X ^ t j * q ∧
      eval 0 q = a * incidence v i j := by
  by_cases eq : j = v i
  · subst j
    exact ⟨C a, by simp [ha, X_pow_mul_C, C_mul_X_pow_eq_monomial], by simp [incidence]⟩
  have z : incidence v i j = 0 := by simp [incidence, Ne.symm eq]
  by_cases h : k j = k (v i)
  · by_cases e : M i j = 0
    · exact ⟨0, by simp [h,e], by simp [z]⟩
    obtain ⟨d,c,hd,he⟩ := tri.strict i j e h eq
    refine ⟨X ^ (d - t j) * C c, ?_, ?_⟩
    · rw [ite_eq_left h, he, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hd.le,
        X_pow_mul_C, C_mul_X_pow_eq_monomial]
    · simp [z, zero_pow (Nat.sub_pos_of_lt hd).ne']
  exact ⟨0, by simp [h], by simp [z]⟩

theorem factor_det (tri : Triangular k t v M) (hm : mass k v = ∑ i, k i) :
    ∃ q : ℚ[X], M.det = X ^ (∑ i, t i) * q ∧
      (eval 0 q) ^ 2 = if Function.Injective v then 1 else 0 := by
  choose a sign ha using tri.diag
  choose p hp ep using fun i j => factor_entry tri i j (a i) (ha i)
  let A : Matrix I I ℚ[X] := Matrix.of p
  refine ⟨A.det, ?_, ?_⟩
  · rw [trim tri hm]
    have e : (Matrix.of fun i j => if k j = k (v i) then M i j else 0) =
        Matrix.of (fun i j => (X : ℚ[X]) ^ t j * A i j) := by
      ext i j : 1
      exact hp i j
    rw [e, Matrix.det_mul_row, ← Finset.prod_pow_eq_pow_sum]
  · have me : (evalRingHom 0).mapMatrix A =
        Matrix.of (fun i j => a i * incidence v i j) := by
      ext i j
      exact ep i j
    have s : (∏ i, a i) ^ 2 = 1 := by rw [← prod_pow]; simp [sign]
    change ((evalRingHom 0) A.det) ^ 2 = _
    rw [RingHom.map_det, me, Matrix.det_mul_column, mul_pow, s, one_mul, square]

def marked (k : I → ℕ) (v : I → I) (M : Matrix I I ℚ[X]) : ℚ[X][X] :=
  monomial (mass k v) (M.det ^ 2)

theorem extract (tri : Triangular k t v M) :
    ((marked k v M).coeff (∑ i, k i)).coeff (2 * ∑ i, t i) =
      if Function.Injective v then 1 else 0 := by
  unfold marked
  by_cases hm : mass k v = ∑ i, k i
  · obtain ⟨q,hq,eq⟩ := factor_det tri hm
    rw [hm, coeff_monomial, ite_eq_left rfl, hq, mul_pow, ← pow_mul,
      Nat.mul_comm 2 (∑ i, t i)]
    have h := coeff_X_pow_mul (q^2) ((∑ i, t i) * 2) 0
    rw [zero_add, coeff_zero_eq_eval_zero, eval_pow, eq] at h
    exact h
  · have hn : ¬Function.Injective v := by
      intro hv
      let e : Equiv.Perm I :=
        Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv,rfl⟩)
      exact hm (Equiv.sum_comp e k)
    simp [coeff_monomial, hm, hn]

variable {b : ℕ} {P : Type} [Fintype P] [DecidableEq P]
variable (B : Board b) (R U E : Finset (Candidate b))
  (k t : Cell b ⊕ P → ℕ) (A : Completion b → Matrix (Cell b ⊕ P) (Cell b ⊕ P) ℚ[X])

def total (M : Finset (Candidate b)) : ℚ[X][X] :=
  ∑ f ∈ univ.filter (LeftOK B R U (E ∩ M)), marked k (padded P f) (A f)

theorem count (tri : ∀ f, LeftOK B R U E f → Triangular k t (padded P f) (A f))
    (M : Finset (Candidate b)) :
    ((total B R U E k A M).coeff (∑ i, k i)).coeff (2 * ∑ i, t i) =
      ((univ.filter (fun f => Joint B R U f ∧ candidateSet f ⊆ E ∩ M)).card : ℚ) := by
  rw [← SharedColumnJoin.count, total, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff, sumSquares]
  refine sum_congr rfl ?_
  intro f hf
  have h : LeftOK B R U E f := by
    have h' := (mem_filter.mp hf).2
    unfold LeftOK at h' ⊢
    exact ⟨h'.1, h'.2.1, h'.2.2.1.trans inter_subset_left, h'.2.2.2⟩
  simp only [extract (tri f h), padded_iff]
  exact (square (target f)).symm

def ask (M : Finset (Candidate b)) :=
  decide (((total B R U E k A M).coeff (∑ i, k i)).coeff (2 * ∑ i, t i) ≠ 0)

def recover := PackedExceptionChecks.solve (ask B R U E k t A)

theorem correct (tri : ∀ f, LeftOK B R U E f → Triangular k t (padded P f) (A f)) :
    let out := recover B R U E k t A
    (∀ f, out.1 = some f → Joint B R U f ∧ candidateSet f ⊆ E) ∧
    (out.1.isSome = true ↔ ∃ f, Joint B R U f ∧ candidateSet f ⊆ E) ∧ out.2 ≤ 1 + b^6 := by
  apply PackedExceptionChecks.solve_for
  intro M
  rw [ask, count B R U E k t A tri]
  simp [subset_inter_iff, and_assoc]

theorem raw (tri : ∀ f, LeftOK B ∅ ∅ univ f → Triangular k t (padded P f) (A f)) :
    let out := recover B ∅ ∅ univ k t A
    (∀ f, out.1 = some f → IsSolution B f) ∧
    (out.1.isSome = true ↔ ∃ f, IsSolution B f) ∧ out.2 ≤ 1 + b^6 := by
  simpa [Joint,Pins] using correct B ∅ ∅ univ k t A tri

end
end Sudoku.Frontier.SimplexOffsetRecovery
