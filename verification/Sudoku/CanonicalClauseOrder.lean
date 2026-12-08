import Sudoku.CanonicalClauseEnumerationBase

/-!
The fixed three-loop traversal visits padded triples in strict lexicographic
order. Decoding a valid triple preserves that order, including the case in
which one clause is a proper prefix of another.
-/

namespace Sudoku.CanonicalClauseEnumeration

theorem triples_pairwise (W : ℕ) : (triples W).Pairwise TripleLt := by
  unfold triples
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_flatMap]
    constructor
    · intro b _
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun h => Or.inr (Or.inr ⟨rfl, rfl, h⟩))
    · apply List.pairwise_lt_range.imp
      intro b d h x hx y hy
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
      exact Or.inr (Or.inl ⟨rfl, h⟩)
  · apply List.pairwise_lt_range.imp
    intro a d h x hx y hy
    obtain ⟨b, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl h

private theorem decoded_succ_head (a b c : ℕ) :
    decoded (a + 1) b c =
      a :: ([b, c].filter (· ≠ 0)).map (· - 1) := by
  simp [decoded, CanonicalClauseData.decoded]

private theorem valid_zero_head {b c : ℕ} (h : Valid 0 b c) : b = 0 ∧ c = 0 := by
  dsimp [Valid, CanonicalClauseData.Valid] at h
  omega

private theorem valid_zero_middle {a c : ℕ} (h : Valid a 0 c) : c = 0 := by
  dsimp [Valid, CanonicalClauseData.Valid] at h
  omega

private theorem decoded_lt_first {a b c d e f : ℕ}
    (ha : Valid a b c) (h : a < d) :
    decoded a b c < decoded d e f := by
  cases d with
  | zero => omega
  | succ d =>
    cases a with
    | zero =>
      obtain ⟨rfl, rfl⟩ := valid_zero_head ha
      rw [decoded_zero, decoded_succ_head]
      exact List.Lex.nil
    | succ a =>
      rw [decoded_succ_head, decoded_succ_head]
      exact List.Lex.rel (by omega)

private theorem decoded_lt_second {a b c e f : ℕ}
    (ha : Valid a b c) (hb : Valid a e f) (h : b < e) :
    decoded a b c < decoded a e f := by
  cases e with
  | zero => omega
  | succ e =>
    cases a with
    | zero =>
      have hh := valid_zero_head hb
      omega
    | succ a =>
      cases b with
      | zero =>
        have hc := valid_zero_middle ha
        subst c
        cases f with
        | zero =>
          rw [decoded_one, decoded_two]
          exact List.Lex.cons List.Lex.nil
        | succ f =>
          rw [decoded_one, decoded_three]
          exact List.Lex.cons List.Lex.nil
      | succ b =>
        cases c <;> cases f <;>
          simp only [decoded_two, decoded_three] <;>
          exact List.Lex.cons (List.Lex.rel (by omega))

private theorem decoded_lt_third {a b c f : ℕ}
    (hb : Valid a b f) (h : c < f) :
    decoded a b c < decoded a b f := by
  cases f with
  | zero => omega
  | succ f =>
    cases b with
    | zero =>
      have hh := valid_zero_middle hb
      omega
    | succ b =>
      cases a with
      | zero =>
        have hh := valid_zero_head hb
        omega
      | succ a =>
        cases c with
        | zero =>
          rw [decoded_two, decoded_three]
          exact List.Lex.cons (List.Lex.cons List.Lex.nil)
        | succ c =>
          rw [decoded_three, decoded_three]
          exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by omega)))

/-- Padded zeros encode proper prefixes, so lexicographic order on the
fixed-length counters agrees with lexicographic order on clause lists. -/
theorem decoded_strictMono {a b c d e f : ℕ}
    (ha : Valid a b c) (hb : Valid d e f)
    (h : TripleLt (a, b, c) (d, e, f)) :
    decoded a b c < decoded d e f := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · exact decoded_lt_first ha h
  · exact decoded_lt_second ha hb h
  · exact decoded_lt_third hb h

theorem candidates_pairwise (W : ℕ) : (candidates W).Pairwise (· < ·) := by
  unfold candidates
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem (p := (triples_pairwise W).filter _)
  intro a b ha hb h
  exact decoded_strictMono
    (of_decide_eq_true (List.mem_filter.mp ha).2)
    (of_decide_eq_true (List.mem_filter.mp hb).2) h

theorem candidates_nodup (W : ℕ) : (candidates W).Nodup :=
  (candidates_pairwise W).imp (fun h => ne_of_lt h)

theorem candidates_sorted (W : ℕ) : (candidates W).Pairwise (· ≤ ·) :=
  (candidates_pairwise W).imp (fun h => le_of_lt h)

end Sudoku.CanonicalClauseEnumeration
