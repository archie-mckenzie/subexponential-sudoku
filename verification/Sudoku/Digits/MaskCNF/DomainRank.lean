import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup

/-! A forward placement mask is scanned in increasing symbol order within
each cell. The number of selected predecessors is the symbol's local rank. -/

namespace Sudoku.Frontier.DigitWireDomain

def enabled (b : ℕ) (bits : List Bool) (c s : ℕ) : Bool :=
  bits[s + b ^ 2 * c]?.getD false

def rank (b : ℕ) (bits : List Bool) (c s : ℕ) : ℕ :=
  ((List.range s).filter (enabled b bits c)).length

def degree (b : ℕ) (bits : List Bool) (c : ℕ) : ℕ := rank b bits c (b ^ 2)

def symbolAt (b : ℕ) (bits : List Bool) (c j : ℕ) : ℕ :=
  (((List.range (b ^ 2)).filter (enabled b bits c))[j]?).getD (b ^ 2)

private theorem lookup_rank (f : ℕ → Bool) {s q : ℕ} (hs : s < q) (he : f s = true) :
    ((List.range q).filter f)[((List.range s).filter f).length]? = some s := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hq : s = q
    · subst q
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [he]
    · have h := ih (by omega)
      have hlen := (List.getElem?_eq_some_iff.mp h).1
      rw [List.getElem?_append_left hlen]
      exact h

variable {b : ℕ} {bits : List Bool} {c s j : ℕ}

theorem rank_zero : rank b bits c 0 = 0 := rfl

theorem rank_succ (s : ℕ) : rank b bits c (s+1) =
    rank b bits c s + (enabled b bits c s).toNat := by
  cases he : enabled b bits c s <;> simp [rank, List.range_succ, he]

theorem rank_le (s : ℕ) : rank b bits c s ≤ s := by
  simpa [rank] using List.length_filter_le (enabled b bits c) (List.range s)

theorem rank_lt_degree_of_enabled (hs : s < b ^ 2) (he : enabled b bits c s = true) :
    rank b bits c s < degree b bits c :=
  (List.getElem?_eq_some_iff.mp (lookup_rank _ hs he)).1

theorem symbolAt_rank_of_enabled (hs : s < b ^ 2) (he : enabled b bits c s = true) :
    symbolAt b bits c (rank b bits c s) = s := by
  simp only [symbolAt, rank, lookup_rank _ hs he, Option.getD_some]

private theorem get_symbolAt (h : j < degree b bits c) :
    ((List.range (b^2)).filter (enabled b bits c))[j]? = some (symbolAt b bits c j) := by
  unfold symbolAt
  rw [List.getElem?_eq_getElem h]
  rfl

theorem symbolAt_lt (h : j < degree b bits c) : symbolAt b bits c j < b ^ 2 :=
  List.mem_range.mp (List.mem_filter.mp (List.mem_iff_getElem?.mpr ⟨_,get_symbolAt h⟩)).1

theorem enabled_symbolAt (h : j < degree b bits c) :
    enabled b bits c (symbolAt b bits c j) = true :=
  (List.mem_filter.mp (List.mem_iff_getElem?.mpr ⟨_,get_symbolAt h⟩)).2

theorem rank_symbolAt (h : j < degree b bits c) : rank b bits c (symbolAt b bits c j) = j := by
  have hn := (List.nodup_range (n := b ^ 2)).filter (enabled b bits c)
  exact hn.eq_of_getElem?_eq (rank_lt_degree_of_enabled (symbolAt_lt h) (enabled_symbolAt h))
    ((lookup_rank _ (symbolAt_lt h) (enabled_symbolAt h)).trans (get_symbolAt h).symm)

end Sudoku.Frontier.DigitWireDomain
