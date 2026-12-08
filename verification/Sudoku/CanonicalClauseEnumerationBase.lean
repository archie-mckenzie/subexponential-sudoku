import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega
import Sudoku.CanonicalClauseData

/-!
The three unary counters use zero as a padding marker. Positive counters
encode literal code `counter - 1`; padding is allowed only at the end.
These definitions describe the order of the fixed three-loop program.
-/

namespace Sudoku.CanonicalClauseEnumeration

abbrev Triple := ℕ × ℕ × ℕ

abbrev decoded := CanonicalClauseData.decoded
abbrev Valid := CanonicalClauseData.Valid

def triples (W : ℕ) : List Triple :=
  (List.range W).flatMap fun a =>
    (List.range W).flatMap fun b => (List.range W).map fun c => (a, b, c)

def candidates (W : ℕ) : List (List ℕ) :=
  ((triples W).filter fun t => decide (Valid t.1 t.2.1 t.2.2)).map
    (fun t => decoded t.1 t.2.1 t.2.2)

def TripleLt (a b : Triple) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨
    (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

@[simp] theorem decoded_zero : decoded 0 0 0 = [] := by simp [decoded, CanonicalClauseData.decoded]

@[simp] theorem decoded_one (a : ℕ) : decoded (a + 1) 0 0 = [a] := by
  simp [decoded, CanonicalClauseData.decoded]

@[simp] theorem decoded_two (a b : ℕ) :
    decoded (a + 1) (b + 1) 0 = [a, b] := by simp [decoded, CanonicalClauseData.decoded]

@[simp] theorem decoded_three (a b c : ℕ) :
    decoded (a + 1) (b + 1) (c + 1) = [a, b, c] := by simp [decoded, CanonicalClauseData.decoded]

@[simp] theorem valid_zero : Valid 0 0 0 := by simp [Valid, CanonicalClauseData.Valid]

@[simp] theorem valid_one (a : ℕ) : Valid (a + 1) 0 0 := by simp [Valid, CanonicalClauseData.Valid]

@[simp] theorem valid_two (a b : ℕ) :
    Valid (a + 1) (b + 1) 0 ↔ a < b := by simp [Valid, CanonicalClauseData.Valid]

@[simp] theorem valid_three (a b c : ℕ) :
    Valid (a + 1) (b + 1) (c + 1) ↔ a < b ∧ b < c := by simp [Valid, CanonicalClauseData.Valid]

theorem mem_triples (a b c W : ℕ) :
    (a, b, c) ∈ triples W ↔ a < W ∧ b < W ∧ c < W := by
  simp [triples]

theorem mem_candidates (C : List ℕ) (W : ℕ) :
    C ∈ candidates W ↔ ∃ a b c, a < W ∧ b < W ∧ c < W ∧
      Valid a b c ∧ decoded a b c = C := by
  simp only [candidates, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨ht, hv⟩, he⟩
    rcases (mem_triples a b c W).mp ht with ⟨ha, hb, hc⟩
    exact ⟨a, b, c, ha, hb, hc, hv, he⟩
  · rintro ⟨a, b, c, ha, hb, hc, hv, he⟩
    exact ⟨(a, b, c), ⟨(mem_triples a b c W).mpr ⟨ha, hb, hc⟩, hv⟩, he⟩

end Sudoku.CanonicalClauseEnumeration
