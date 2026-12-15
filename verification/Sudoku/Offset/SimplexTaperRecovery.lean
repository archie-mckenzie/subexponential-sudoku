import Sudoku.Offset.SharedColumnJoin

/-! Extracting the common completion count from triangular request rows.
The marker counts the sum of all requested weights. Equality with the
sum of all column weights forces every nonzero permutation term onto
the requested columns. The marker may have repeated weights.
The evaluation cost of the marked sum is a separate question. -/

namespace Sudoku.Frontier.SimplexTaperRecovery
open Finset CauchyJoin ThirdDigitJoin SharedColumnJoin
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The requested entry has sign ±1. Every other nonzero entry
has strictly smaller weight. -/
structure Triangular (w : I → ℕ) (v : I → I) (A : Matrix I I ℚ) : Prop where
  diag : ∀ i, A i (v i) ^ 2 = 1
  below : ∀ i j, A i j ≠ 0 → j ≠ v i → w j < w (v i)

def mass (w : I → ℕ) (v : I → I) := ∑ i, w (v i)

/-- If the marker matches, we may replace all the lower terms by zeros. -/
theorem exact_det {w : I → ℕ} {v : I → I} {A : Matrix I I ℚ}
    (tri : Triangular w v A) (hm : mass w v = ∑ i, w i) :
    A.det = (∏ i, A i (v i)) * (incidence v).det := by
  rw [← Matrix.det_mul_column, Matrix.det_apply, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases hit : ∀ j, j = v (σ j)
  · apply prod_congr rfl
    intro j _
    simp [incidence, ← hit j]
  · push Not at hit
    obtain ⟨k, hk⟩ := hit
    have hz : ∃ j, A (σ j) j = 0 := by
      by_contra! hn
      have le (j : I) : w j ≤ w (v (σ j)) := by
        by_cases he : j = v (σ j)
        · exact le_of_eq (congrArg w he)
        exact (tri.below _ _ (hn j) he).le
      have lt : (∑ j, w j) < ∑ j, w (v (σ j)) :=
        sum_lt_sum (fun j _ => le j) ⟨k, mem_univ _, tri.below _ _ (hn k) hk⟩
      exact lt.ne ((Equiv.sum_comp σ (fun i => w (v i))).trans hm).symm
    obtain ⟨j, hj⟩ := hz
    rw [prod_eq_zero (f := fun i => A (σ i) i) (mem_univ j) hj]
    symm
    apply prod_eq_zero (mem_univ k)
    simp [incidence, Ne.symm hk]

def marked (w : I → ℕ) (v : I → I) (A : Matrix I I ℚ) : Polynomial ℚ :=
  Polynomial.monomial (mass w v) (A.det ^ 2)

theorem extract {w : I → ℕ} {v : I → I} {A : Matrix I I ℚ}
    (tri : Triangular w v A) :
    (marked w v A).coeff (∑ i, w i) =
      if Function.Injective v then 1 else 0 := by
  unfold marked
  by_cases hm : mass w v = ∑ i, w i
  · have hprod : (∏ i, A i (v i)) ^ 2 = 1 := by
      rw [← prod_pow]
      simp [tri.diag]
    rw [exact_det tri hm, mul_pow, hprod, one_mul, square]
    simp [hm]
  · have hn : ¬Function.Injective v := by
      intro hv
      let e : Equiv.Perm I :=
        Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv,rfl⟩)
      exact hm (Equiv.sum_comp e w)
    simp [Polynomial.coeff_monomial, hm, hn]

/-- Common coordinates for the target columns. We allow any subset of the
word and monomial pairs in a fibre and any finite padding at the board level. -/
structure Layout (I : Type) (u h : ℕ) where
  tag : I → ℕ
  word : I → Fin u → Bool
  expo : I → Fin h → ℕ
  cap : ℕ
  bound : ∀ i, (∑ a, expo i a) ≤ cap
  sep : ∀ i j, tag i = tag j → word i = word j → expo i = expo j → i = j

variable {u h : ℕ}

/-- The word factor from the row of I + [x ≠ y] N, with
N = [[1,−1],[1,−1]]. -/
def bit (x y z : Bool) : ℚ :=
  (if x = z then 1 else 0) + (if x = y then 0 else if z then -1 else 1)

theorem bit_diag (x y : Bool) : bit x y y ^ 2 = 1 := by
  cases x <;> cases y <;> norm_num [bit]

theorem bit_le (x y z : Bool) (hn : bit x y z ≠ 0) : z.toNat ≤ y.toNat := by
  cases x <;> cases y <;> cases z <;> simp [bit] at hn ⊢

/-- The entry at output exponent r, input exponent c of the shift P(X+s). -/
def shift (s : ℚ) (r c : ℕ) : ℚ :=
  (c.choose r : ℚ) * s ^ (c-r)

theorem shift_le (s : ℚ) (r c : ℕ) (hn : shift s r c ≠ 0) : r ≤ c := by
  by_contra! hlt
  exact hn (by simp [shift, Nat.choose_eq_zero_of_lt hlt])

def score (L : Layout I u h) (i : I) :=
  (∑ a, (L.word i a).toNat) + (L.cap - ∑ a, L.expo i a)

def origin (L : Layout I u h) (v : I → I) (x : I → Fin u → Bool)
    (s : I → Fin h → ℚ) : Matrix I I ℚ :=
  Matrix.of fun i j => if L.tag j = L.tag (v i) then
    (∏ a, bit (x i a) (L.word (v i) a) (L.word j a)) *
    (∏ a, shift (s i a) (L.expo (v i) a) (L.expo j a))
    else 0

omit [Fintype I] [DecidableEq I] in
theorem origin_triangular (L : Layout I u h) (v : I → I) (x : I → Fin u → Bool)
    (s : I → Fin h → ℚ) : Triangular (score L) v (origin L v x s) := by
  constructor
  · intro i
    simp [origin, shift, ← prod_pow, bit_diag]
  intro i j hn hd
  simp only [origin, Matrix.of_apply] at hn
  split at hn
  next ht =>
    obtain ⟨hb, he⟩ := mul_ne_zero_iff.mp hn
    have bnd (a : Fin u) : (L.word j a).toNat ≤ (L.word (v i) a).toNat :=
      bit_le _ _ _ (prod_ne_zero_iff.mp hb a (mem_univ _))
    have expBnd (a : Fin h) : L.expo (v i) a ≤ L.expo j a :=
      shift_le _ _ _ (prod_ne_zero_iff.mp he a (mem_univ _))
    have bsum := sum_le_sum (s := univ) (fun a _ => bnd a)
    have esum := sum_le_sum (s := univ) (fun a _ => expBnd a)
    have hj := L.bound j
    unfold score
    by_contra! rev
    apply hd
    apply L.sep j (v i) ht
    · have eq : (∑ a, (L.word j a).toNat) = ∑ a, (L.word (v i) a).toNat := by omega
      funext a
      have ha := (sum_eq_sum_iff_of_le fun a _ => bnd a).mp eq a (mem_univ _)
      have inj (x y : Bool) : x.toNat = y.toNat → x = y := by cases x <;> cases y <;> decide
      exact inj _ _ ha
    · have eq : (∑ a, L.expo (v i) a) = ∑ a, L.expo j a := by omega
      funext a
      exact ((sum_eq_sum_iff_of_le fun a _ => expBnd a).mp eq a (mem_univ _)).symm
  next => exact (hn rfl).elim

variable {b : ℕ} {P : Type} [Fintype P] [DecidableEq P]

/-- Use one extra, distinct fixed request for each padding row. -/
def padded (P : Type) (f : Completion b) : Cell b ⊕ P → Cell b ⊕ P :=
  Sum.map (target f) id

theorem padded_iff (P : Type) (f : Completion b) :
    Function.Injective (padded P f) ↔ Function.Injective (target f) := by
  constructor
  · intro h x y he
    exact Sum.inl.inj (h (show padded P f (.inl x) = padded P f (.inl y) by simp [padded, he]))
  · intro h
    rintro (x|x) (y|y) he <;> simp [padded, h.eq_iff] at he ⊢ <;> assumption

variable (B : Board b) (R U E : Finset (Candidate b))
  (w : Cell b ⊕ P → ℕ) (A : Completion b → Matrix (Cell b ⊕ P) (Cell b ⊕ P) ℚ)

def total (M : Finset (Candidate b)) : Polynomial ℚ :=
  ∑ f ∈ univ.filter (LeftOK B R U (E ∩ M)), marked w (padded P f) (A f)

theorem count (tri : ∀ f, LeftOK B R U E f → Triangular w (padded P f) (A f))
    (M : Finset (Candidate b)) :
    (total B R U E w A M).coeff (∑ i, w i) =
      ((univ.filter (fun f => Joint B R U f ∧ candidateSet f ⊆ E ∩ M)).card : ℚ) := by
  rw [← SharedColumnJoin.count, total, Polynomial.finsetSum_coeff, sumSquares]
  refine sum_congr rfl ?_
  intro f hf
  have h : LeftOK B R U E f := by
    have h' := (mem_filter.mp hf).2
    unfold LeftOK at h' ⊢
    exact ⟨h'.1, h'.2.1, h'.2.2.1.trans inter_subset_left, h'.2.2.2⟩
  simp only [extract (tri f h), padded_iff]
  exact (square (target f)).symm

def ask (M : Finset (Candidate b)) :=
  decide ((total B R U E w A M).coeff (∑ i, w i) ≠ 0)

def recover := PackedExceptionChecks.solve (ask B R U E w A)

theorem correct (tri : ∀ f, LeftOK B R U E f → Triangular w (padded P f) (A f)) :
    let out := recover B R U E w A
    (∀ f, out.1 = some f → Joint B R U f ∧ candidateSet f ⊆ E) ∧
    (out.1.isSome = true ↔ ∃ f, Joint B R U f ∧ candidateSet f ⊆ E) ∧ out.2 ≤ 1 + b^6 := by
  apply PackedExceptionChecks.solve_for
  intro M
  rw [ask, count B R U E w A tri]
  simp [subset_inter_iff, and_assoc]

variable (L : Layout (Cell b ⊕ P) u h) (x : Cell b ⊕ P → Fin u → Bool)
  (s : Completion b → Cell b ⊕ P → Fin h → ℚ)

theorem origin_count (M : Finset (Candidate b)) :
    (total B R U E (score L) (fun f => origin L (padded P f) x (s f)) M).coeff
        (∑ i, score L i) =
      ((univ.filter (fun f => Joint B R U f ∧ candidateSet f ⊆ E ∩ M)).card : ℚ) := by
  apply count
  exact fun f _ => origin_triangular L (padded P f) x (s f)

/-- The concrete word shear and translated monomial rows need no external
triangularity hypothesis. The bound counts calls to coefficient extraction. -/
theorem origin_correct :
    let out := recover B R U E (score L) (fun f => origin L (padded P f) x (s f))
    (∀ f, out.1 = some f → Joint B R U f ∧ candidateSet f ⊆ E) ∧
    (out.1.isSome = true ↔ ∃ f, Joint B R U f ∧ candidateSet f ⊆ E) ∧ out.2 ≤ 1 + b^6 := by
  apply correct
  exact fun f _ => origin_triangular L (padded P f) x (s f)

theorem raw :
    let out := recover B ∅ ∅ univ (score L) (fun f => origin L (padded P f) x (s f))
    (∀ f, out.1 = some f → IsSolution B f) ∧
    (out.1.isSome = true ↔ ∃ f, IsSolution B f) ∧ out.2 ≤ 1 + b^6 := by
  simpa [Joint, Pins] using origin_correct B ∅ ∅ univ L x s

end
end Sudoku.Frontier.SimplexTaperRecovery
