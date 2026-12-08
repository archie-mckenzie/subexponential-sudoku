import OAI.Algorithms.SubexponentialSAT.SAT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# A linear 3-CNF encoding of exactly one

A state bit records whether one input has already been selected.  Each
transition adds the next Boolean input without allowing the sum to exceed one.
-/
namespace Sudoku.SequentialOneCNF

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- `q = p + x` on Boolean values, using four clauses of width at most three. -/
def transition (x p q : V) : SAT.CNF V :=
  {{⟨p, false⟩, ⟨q, true⟩},
   {⟨x, false⟩, ⟨q, true⟩},
   {⟨p, true⟩, ⟨x, true⟩, ⟨q, false⟩},
   {⟨p, false⟩, ⟨x, false⟩}}

theorem transition_eval_iff (a : V → Bool) (x p q : V) :
    (transition x p q).eval a = true ↔
      (a q).toNat = (a p).toNat + (a x).toNat := by
  simp only [transition, SAT.CNF.eval_eq_true, SAT.Clause.eval_eq_true,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, exists_eq_or_imp,
    SAT.Literal.eval_eq_true]
  cases hx : a x <;> cases hp : a p <;> cases hq : a q <;> simp_all

def formula {n : ℕ} (input : Fin n → V) (state : Fin (n + 1) → V) : SAT.CNF V :=
  {{⟨state 0, false⟩}, {⟨state (Fin.last n), true⟩}} ∪
    Finset.univ.biUnion (fun i : Fin n =>
      transition (input i) (state i.castSucc) (state i.succ))

/-- A state certificate for exactly one selected input. -/
def ValidPrefix {n : ℕ} (x : Fin n → Bool) (p : Fin (n+1) → Bool) : Prop :=
  p 0 = false ∧ p (Fin.last n) = true ∧
    ∀ i : Fin n, (p i.succ).toNat = (p i.castSucc).toNat + (x i).toNat

theorem formula_eval_iff {n : ℕ} (a : V → Bool)
    (input : Fin n → V) (state : Fin (n + 1) → V) :
    (formula input state).eval a = true ↔
      ValidPrefix (a ∘ input) (a ∘ state) := by
  have hbi : SAT.CNF.eval a (Finset.univ.biUnion (fun i : Fin n =>
      transition (input i) (state i.castSucc) (state i.succ))) = true ↔
      ∀ i : Fin n, (transition (input i) (state i.castSucc) (state i.succ)).eval a = true := by
    simp only [SAT.CNF.eval_eq_true, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro h i C hC
      exact h C ⟨i, hC⟩
    · rintro h C ⟨i, hi⟩
      exact h i C hi
  have hu : (formula input state).eval a = true ↔
      ({{⟨state 0, false⟩}, {⟨state (Fin.last n), true⟩}} : SAT.CNF V).eval a = true ∧
      SAT.CNF.eval a (Finset.univ.biUnion (fun i : Fin n =>
        transition (input i) (state i.castSucc) (state i.succ))) = true := by
    simp only [formula, SAT.CNF.eval_eq_true, Finset.mem_union, or_imp, forall_and]
  rw [hu, hbi]
  simp only [transition_eval_iff]
  simp [SAT.CNF.eval_eq_true, SAT.Clause.eval_eq_true, ValidPrefix, Function.comp_def, and_assoc]

theorem prefix_count {n : ℕ} (x : Fin n → Bool) (p : Fin (n+1) → Bool)
    (h : ∀ i : Fin n, (p i.succ).toNat = (p i.castSucc).toNat + (x i).toNat) :
    (p (Fin.last n)).toNat = (p 0).toNat + ∑ i, (x i).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (p ((Fin.last n).castSucc)).toNat =
        (p 0).toNat + ∑ i : Fin n, (x i.castSucc).toNat :=
      ih (fun i => x i.castSucc) (fun i => p i.castSucc) (fun i => h i.castSucc)
    have hl : (p (Fin.last (n+1))).toNat =
        (p ((Fin.last n).castSucc)).toNat + (x (Fin.last n)).toNat := by
      simpa only [Fin.succ_last, Nat.succ_eq_add_one] using h (Fin.last n)
    rw [hl, ht, Fin.sum_univ_castSucc]
    omega

/-- Number of selected inputs strictly before a given state index. -/
def partialCount {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < k then (x i).toNat else 0

@[simp] theorem partialCount_zero {n : ℕ} (x : Fin n → Bool) : partialCount x 0 = 0 := by
  simp [partialCount]

@[simp] theorem partialCount_last {n : ℕ} (x : Fin n → Bool) :
    partialCount x n = ∑ i, (x i).toNat := by
  simp [partialCount]

theorem partialCount_le {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    partialCount x k ≤ ∑ i, (x i).toNat := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem partialCount_succ {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    partialCount x (i.val + 1) = partialCount x i.val + (x i).toNat := by
  have hs : ∀ j : Fin n,
      (if j.val < i.val + 1 then (x j).toNat else 0) =
      (if j.val < i.val then (x j).toNat else 0) +
      (if j = i then (x i).toNat else 0) := by
    intro j
    by_cases hji : j = i
    · subst j; simp
    · have hn : j.val ≠ i.val := fun h => hji (Fin.ext h)
      split_ifs <;> omega
  simp only [partialCount, hs, Finset.sum_add_distrib]
  simp

theorem exists_prefix_iff {n : ℕ} (x : Fin n → Bool) :
    (∃ p : Fin (n+1) → Bool, ValidPrefix x p) ↔ ∑ i, (x i).toNat = 1 := by
  constructor
  · rintro ⟨p, h0, hn, ht⟩
    simpa [h0, hn] using (prefix_count x p ht).symm
  · intro hx
    let p : Fin (n+1) → Bool := fun i => decide (partialCount x i.val = 1)
    have hp (i : Fin (n+1)) : (p i).toNat = partialCount x i.val := by
      have hi := (partialCount_le x i.val).trans_eq hx
      dsimp [p]
      interval_cases h : partialCount x i.val <;> simp
    refine ⟨p, ?_, ?_, ?_⟩
    · simp [p]
    · simp [p, hx]
    · intro i
      rw [hp, hp]
      exact partialCount_succ x i

theorem count_one_iff_unique {n : ℕ} (x : Fin n → Bool) :
    (∑ i, (x i).toNat = 1) ↔ ∃! i, x i = true := by
  have hsum : (∑ i, (x i).toNat) = (Finset.univ.filter fun i => x i = true).card := by
    simp only [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> simp
  rw [hsum, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have : i ∈ Finset.univ.filter (fun j => x j = true) := by rw [hi]; simp
    refine ⟨i, (Finset.mem_filter.mp this).2, ?_⟩
    intro j hj
    have : j ∈ Finset.univ.filter (fun j => x j = true) := by simp [hj]
    simpa [hi] using this
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => hu j hj, fun h => h ▸ hi⟩

private theorem card_pair_le {α : Type*} [DecidableEq α] (a b : α) :
    ({a,b} : Finset α).card ≤ 2 := by
  have h := Finset.card_insert_le a ({b} : Finset α)
  simpa using h

private theorem card_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a,b,c} : Finset α).card ≤ 3 := by
  have h := Finset.card_insert_le a ({b,c} : Finset α)
  have h' := card_pair_le b c
  omega

theorem card_transition_le (x p q : V) : (transition x p q).card ≤ 4 := by
  have h := Finset.card_insert_le
    ({⟨p, false⟩, ⟨q, true⟩} : SAT.Clause V)
    {{⟨x, false⟩, ⟨q, true⟩}, {⟨p, true⟩, ⟨x, true⟩, ⟨q, false⟩},
      {⟨p, false⟩, ⟨x, false⟩}}
  have h' := card_triple_le
    ({⟨x, false⟩, ⟨q, true⟩} : SAT.Clause V)
    {⟨p, true⟩, ⟨x, true⟩, ⟨q, false⟩} {⟨p, false⟩, ⟨x, false⟩}
  unfold transition
  omega

theorem width_transition (x p q : V) : SAT.WidthAtMost 3 (transition x p q) := by
  intro C hC
  simp only [transition, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact (card_pair_le _ _).trans (by decide)
  · exact (card_pair_le _ _).trans (by decide)
  · exact card_triple_le _ _ _
  · exact (card_pair_le _ _).trans (by decide)

theorem width_formula {n : ℕ} (input : Fin n → V) (state : Fin (n+1) → V) :
    SAT.WidthAtMost 3 (formula input state) := by
  intro C hC
  simp only [formula, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
  rcases hC with (rfl | rfl) | ⟨i, hi⟩
  · simp
  · simp
  · exact width_transition _ _ _ C hi

theorem card_formula_le {n : ℕ} (input : Fin n → V) (state : Fin (n+1) → V) :
    (formula input state).card ≤ 4 * n + 2 := by
  have h₁ := Finset.card_union_le
    ({{⟨state 0, false⟩}, {⟨state (Fin.last n), true⟩}} : SAT.CNF V)
    (Finset.univ.biUnion (fun i : Fin n =>
      transition (input i) (state i.castSucc) (state i.succ)))
  have h₂ := card_pair_le
    ({⟨state 0, false⟩} : SAT.Clause V) {⟨state (Fin.last n), true⟩}
  have h₃ := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin n)))
    (t := fun i => transition (input i) (state i.castSucc) (state i.succ))
  have h₄ : (∑ i : Fin n, (transition (input i) (state i.castSucc) (state i.succ)).card)
      ≤ 4 * n := by
    calc
      _ ≤ ∑ _i : Fin n, 4 := Finset.sum_le_sum (fun i _ => card_transition_le _ _ _)
      _ = _ := by simp [Nat.mul_comm]
  unfold formula
  omega

end Sudoku.SequentialOneCNF
