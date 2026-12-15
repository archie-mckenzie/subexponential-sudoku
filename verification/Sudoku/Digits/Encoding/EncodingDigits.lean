import Sudoku.Digits.Encoding.EncodingSize
import Sudoku.Digits.Encoding.EncodingDomainBridge
import Sudoku.SequentialOneCNF
import Mathlib.Algebra.BigOperators.Fin

/-!
Each local choice is a word of fixed length `d` over a cell-specific radix.
One sequential exactly-one counter per digit supplies the rails.
A forbidden pair of words gives a clause with at most `2*d` literals.
-/

namespace Sudoku.Frontier.Digits

open OAI.Algorithms.SubexponentialSAT EncodingSize

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Word (d : ℕ) (r : I → ℕ) (i : I) := Fin d → Fin (r i)
abbrev Entry (d : ℕ) (r : I → ℕ) := (i : I) × Word d r i

variable (d : ℕ) (r : I → ℕ)

def sel (i : I) (g : Fin d) (x : Fin (r i)) : DigitVar d r := ⟨i, g, .inl x⟩
def state (i : I) (g : Fin d) (x : Fin (r i + 1)) : DigitVar d r := ⟨i, g, .inr x⟩

def rails : SAT.CNF (DigitVar d r) :=
  Finset.univ.biUnion fun i : I => Finset.univ.biUnion fun g : Fin d =>
    SequentialOneCNF.formula (sel d r i g) (state d r i g)

def negClause (p : Entry d r) : SAT.Clause (DigitVar d r) :=
  Finset.univ.image fun g : Fin d => ⟨sel d r p.1 g (p.2 g), false⟩

def pairClause (p q : Entry d r) : SAT.Clause (DigitVar d r) :=
  negClause d r p ∪ negClause d r q

variable (conflict : Entry d r → Entry d r → Prop) [DecidableRel conflict]

def forbidden : SAT.CNF (DigitVar d r) :=
  (Finset.univ.filter (fun z : Entry d r × Entry d r => conflict z.1 z.2)).image
    fun z => pairClause d r z.1 z.2

def formula : SAT.CNF (DigitVar d r) := rails d r ∪ forbidden d r conflict

def Selected (a : SAT.Assignment (DigitVar d r)) (p : Entry d r) : Prop :=
  ∀ g, a (sel d r p.1 g (p.2 g)) = true

omit [Fintype I] in
theorem eval_negClause_iff (a : SAT.Assignment (DigitVar d r)) (p : Entry d r) :
    (negClause d r p).eval a = true ↔ ¬Selected d r a p := by
  classical
  simp [negClause, Selected, SAT.Clause.eval_eq_true]

omit [Fintype I] in
theorem eval_pairClause_iff (a : SAT.Assignment (DigitVar d r)) (p q : Entry d r) :
    (pairClause d r p q).eval a = true ↔ ¬(Selected d r a p ∧ Selected d r a q) := by
  classical
  have hu : (pairClause d r p q).eval a = true ↔
      (negClause d r p).eval a = true ∨ (negClause d r q).eval a = true := by
    simp only [pairClause, SAT.Clause.eval_eq_true, Finset.mem_union]
    constructor
    · rintro ⟨x, hx | hx, hv⟩
      · exact Or.inl ⟨x, hx, hv⟩
      · exact Or.inr ⟨x, hx, hv⟩
    · rintro (⟨x, hx, hv⟩ | ⟨x, hx, hv⟩)
      · exact ⟨x, Or.inl hx, hv⟩
      · exact ⟨x, Or.inr hx, hv⟩
  rw [hu, eval_negClause_iff, eval_negClause_iff]
  tauto

theorem eval_formula_iff (a : SAT.Assignment (DigitVar d r)) :
    (formula d r conflict).eval a = true ↔
      (∀ i g, SequentialOneCNF.ValidPrefix (a ∘ sel d r i g) (a ∘ state d r i g)) ∧
      ∀ p q, conflict p q → ¬(Selected d r a p ∧ Selected d r a q) := by
  have hr : (rails d r).eval a = true ↔
      ∀ i g, (SequentialOneCNF.formula (sel d r i g) (state d r i g)).eval a = true := by
    simp only [SAT.CNF.eval_eq_true, rails, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro h i g c hc
      exact h c ⟨i, g, hc⟩
    · rintro h c ⟨i, g, hc⟩
      exact h i g c hc
  have hf : (forbidden d r conflict).eval a = true ↔
      ∀ p q, conflict p q → (pairClause d r p q).eval a = true := by
    simp only [SAT.CNF.eval_eq_true, forbidden, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · intro h p q hc
      exact h _ ⟨p, q, hc, rfl⟩
    · rintro h c ⟨p, q, hc, rfl⟩
      exact h p q hc
  have hu : (formula d r conflict).eval a = true ↔
      (rails d r).eval a = true ∧ (forbidden d r conflict).eval a = true := by
    simp only [formula, SAT.CNF.eval_eq_true, Finset.mem_union, or_imp, forall_and]
  rw [hu, hr, hf]
  simp only [SequentialOneCNF.formula_eval_iff, eval_pairClause_iff]

theorem satisfiable_iff :
    SAT.Satisfiable (formula d r conflict) ↔
      ∃ pick : (i : I) → Word d r i, ∀ i j, ¬conflict ⟨i, pick i⟩ ⟨j, pick j⟩ := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hr, hf⟩ := (eval_formula_iff d r conflict a).mp ha
    have hchoice (i : I) (g : Fin d) : ∃! x, a (sel d r i g x) = true := by
      exact (SequentialOneCNF.count_one_iff_unique _).mp
        ((SequentialOneCNF.exists_prefix_iff _).mp ⟨_, hr i g⟩)
    choose digit hd using fun i g => (hchoice i g).exists
    exact ⟨digit, fun i j hij => hf _ _ hij ⟨hd i, hd j⟩⟩
  · rintro ⟨pick, hp⟩
    let value (i : I) (g : Fin d) (x : Fin (r i)) := decide (x = pick i g)
    have hd (i : I) (g : Fin d) : ∃! x, value i g x = true := by
      exact ⟨pick i g, by simp [value], fun x hx => by simpa [value] using hx⟩
    choose p hstate using fun i g => (SequentialOneCNF.exists_prefix_iff _).mpr
      ((SequentialOneCNF.count_one_iff_unique _).mpr (hd i g))
    let a : SAT.Assignment (DigitVar d r) := fun v =>
      Sum.elim (value v.1 v.2.1) (p v.1 v.2.1) v.2.2
    refine ⟨a, (eval_formula_iff d r conflict a).mpr ⟨hstate, ?_⟩⟩
    have hs (i : I) (x : Word d r i) (h : Selected d r a ⟨i,x⟩) : x = pick i := by
      funext g
      simpa [a, sel, value] using h g
    rintro ⟨i,x⟩ ⟨j,y⟩ hxy ⟨hx, hy⟩
    exact hp i j (hs i x hx ▸ hs j y hy ▸ hxy)

theorem width_formula : SAT.WidthAtMost (max 3 (2 * d)) (formula d r conflict) := by
  have hn (p : Entry d r) : (negClause d r p).card ≤ d :=
    Finset.card_image_le.trans (by simp)
  intro c hc
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp h
    exact (SequentialOneCNF.width_formula _ _ c hg).trans (Nat.le_max_left ..)
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    apply le_trans _ (Nat.le_max_right ..)
    exact (Finset.card_union_le _ _).trans (by simpa [two_mul] using Nat.add_le_add (hn z.1) (hn z.2))

section Ranked

variable (t : I → ℕ)

abbrev rad (i : I) := digitRadix d (t i)

/-- Padding an indexed domain to a full word space increases its number of
entries by at most a fixed factor (and one entry for an empty domain). -/
theorem radix_pow_le (hd : d ≠ 0) (n : ℕ) : digitRadix d n ^ d ≤ 2^d * (n+1) := by
  by_cases hz : Nat.nthRoot d n = 0
  · simp only [digitRadix, hz, zero_add, one_pow]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.zero_lt_succ _))
  · calc
      _ ≤ (2 * Nat.nthRoot d n) ^ d :=
        Nat.pow_le_pow_left (by unfold digitRadix; omega) _
      _ = 2^d * Nat.nthRoot d n ^ d := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_nthRoot_le (.inl hd)).trans (Nat.le_succ _))

omit [DecidableEq I] in
/-- The pair-clause generator checks the square of a word space which is
linear in the number of cells plus listed candidates for fixed `d`. -/
theorem card_entries_le (hd : d ≠ 0) :
    Fintype.card (Entry d (rad d t)) ≤ 2^d * ((∑ i, t i) + Fintype.card I) := by
  simp only [Entry, Word, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ ∑ i, 2^d * (t i + 1) := Finset.sum_le_sum fun i _ => radix_pow_le d hd (t i)
    _ = _ := by rw [← Finset.mul_sum]; simp [Finset.sum_add_distrib]

/-- Out-of-domain words decode to `none`, including all words at an empty cell. -/
def decode (v : Entry d (rad d t)) : Option (Fin (t v.1)) :=
  let n := (finFunctionFinEquiv v.2).val
  if h : n < t v.1 then some ⟨n,h⟩ else none

def wordOf (hd : d ≠ 0) (i : I) (a : Fin (t i)) : Word d (rad d t) i :=
  finFunctionFinEquiv.symm ⟨a.val, a.isLt.trans (lt_digitRadix_pow hd _)⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem decode_wordOf (hd : d ≠ 0) (i : I) (a : Fin (t i)) :
    decode d t ⟨i,wordOf d t hd i a⟩ = some a := by
  simp [decode, wordOf, a.isLt]

variable (bad : (i : I) → Fin (t i) → (j : I) → Fin (t j) → Prop)
  [∀ i x j y, Decidable (bad i x j y)]

def wordConflict (p q : Entry d (rad d t)) : Prop :=
  match decode d t p, decode d t q with
  | some x, some y => bad p.1 x q.1 y
  | _, _ => True

instance : DecidableRel (wordConflict d t bad) := fun p q => by
  unfold wordConflict
  split <;> infer_instance

def domainFormula := formula d (rad d t) (wordConflict d t bad)

theorem domainFormula_iff (hd : d ≠ 0) :
    SAT.Satisfiable (domainFormula d t bad) ↔
      ∃ pick : (i : I) → Fin (t i), ∀ i j, ¬bad i (pick i) j (pick j) := by
  rw [domainFormula, satisfiable_iff]
  constructor
  · rintro ⟨w, hw⟩
    have h (i : I) : ∃ x, decode d t ⟨i,w i⟩ = some x := by
      cases hx : decode d t ⟨i,w i⟩ with
      | none => exact False.elim ((hw i i) (by simp [wordConflict, hx]))
      | some x => exact ⟨x,rfl⟩
    choose pick hp using h
    exact ⟨pick, fun i j hbad => hw i j (by simpa [wordConflict, hp] using hbad)⟩
  · rintro ⟨pick, hp⟩
    exact ⟨fun i => wordOf d t hd i (pick i), fun i j => by
      simpa [wordConflict] using hp i j⟩

end Ranked

section Sudoku

variable {b : ℕ} (K : Finset (Finset (Requirement b)))

abbrev lists := Domains.candidateLists (BinaryCSP.placements K)

def containerFormula := domainFormula d (fun c => (lists K c).length)
  (Domains.indexConflict (lists K))

theorem containerFormula_correct (hd : d ≠ 0) (board : Board b)
    (hK : K ⊆ SetCoverReduction.setFamily board) :
    SAT.Satisfiable (containerFormula d K) ↔ SparseCoverApplication.RestrictedSolution board K :=
  (domainFormula_iff d _ _ hd).trans (EncodingLeaf.containerIndexFeasible_iff board K hK)

theorem containerFormula_width : SAT.WidthAtMost (max 3 (2*d)) (containerFormula d K) :=
  width_formula d _ _

theorem containerFormula_vars_le (hd : d ≠ 0) (board : Board b)
    (hK : K ⊆ SetCoverReduction.setFamily board) (X : ℕ) (hm : K.card ≤ b^4 * X^d) :
    Fintype.card (DigitVar d (rad d (fun c => (lists K c).length))) ≤
      d * b^4 * (2 * X + 3) := by
  rw [← card_cell] at hm ⊢
  apply card_digitVar_of_total_le hd
  simpa only [lists, Domains.sum_candidateLists_length, BinaryCSP.placements_card board K hK] using hm

end Sudoku

end Sudoku.Frontier.Digits
