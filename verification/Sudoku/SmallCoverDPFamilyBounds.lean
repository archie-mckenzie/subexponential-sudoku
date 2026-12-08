import Sudoku.SmallCoverDPFamilyProgram

/-! Representation invariants of the tables produced by the family loop. -/

namespace Sudoku.SmallCoverDPFamilyBounds

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilyProgram

def Complete (masks : List (List Bool)) (table : List (List Bool × List Bool)) : Prop :=
  ∀ mask ∈ masks, ∃ bits, table.lookup mask = some bits

def Width (K W : ℕ) (table : List (List Bool × List Bool)) : Prop :=
  ∀ p ∈ table, p.1.length ≤ K ∧ p.2.length ≤ W

def Closed (masks : List (List Bool)) (edge : List Bool) : Prop :=
  ∀ mask ∈ masks, mask.length = edge.length ∧
    SmallCoverDPCellProgram.differenceWord mask edge ∈ masks

theorem valid_of_complete (masks : List (List Bool)) (table : List (List Bool × List Bool))
    (edge : List Bool) (hc : Complete masks table) (hclosed : Closed masks edge) :
    ∀ mask ∈ masks, SmallCoverDPRowExecution.ValidMask table edge mask := by
  intro mask hm
  obtain ⟨hl, hd⟩ := hclosed mask hm
  obtain ⟨x, hx⟩ := hc mask hm
  obtain ⟨y, hy⟩ := hc _ hd
  exact ⟨hl, x, y, hx, hy⟩

theorem updated_complete (masks : List (List Bool)) (table : List (List Bool × List Bool))
    (edge weight : List Bool) : Complete masks (updatedTable masks table edge weight) := by
  intro mask hm
  exact ⟨SmallCoverDPCellProgram.result table edge weight mask,
    SmallCoverDPRowExecution.updatedTable_lookup masks table edge weight mask hm⟩

theorem width_mono {K W W' : ℕ} {table : List (List Bool × List Bool)}
    (h : Width K W table) (hle : W ≤ W') : Width K W' table := by
  intro p hp
  obtain ⟨hk, hw⟩ := h p hp
  exact ⟨hk, hw.trans hle⟩

theorem updated_width (masks : List (List Bool)) (table : List (List Bool × List Bool))
    (edge weight : List Bool) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (ht : Width K W table)
    (hw : weight.length ≤ W) :
    Width K (W + 1) (updatedTable masks table edge weight) := by
  have h := SmallCoverDPRowExecution.updatedTable_width masks table edge weight K W
    (fun p hp => (ht p hp).2) hm
  simpa only [Width, updatedTable, SmallCoverDPRowExecution.updatedTable,
    Nat.max_eq_left hw] using h

theorem runTables_complete (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (hc : Complete masks table) :
    Complete masks (runTables masks target family selection table) := by
  induction family generalizing selection table with
  | nil => exact hc
  | cons pair rest ih =>
    rcases pair with ⟨edge, weight⟩
    cases selection with
    | nil => exact ih [] table hc
    | cons selected selection =>
      apply ih
      split
      · exact updated_complete masks table edge weight
      · exact hc

theorem runTables_length_le (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (hl : table.length ≤ masks.length) :
    (runTables masks target family selection table).length ≤ masks.length := by
  induction family generalizing selection table with
  | nil => exact hl
  | cons pair rest ih =>
    rcases pair with ⟨edge, weight⟩
    cases selection with
    | nil => exact ih [] table hl
    | cons selected selection =>
      apply ih
      split
      · simp [updatedTable]
      · exact hl

/-- Every candidate increases the permitted word width by at most one.
The estimate includes high zero padding left by the physical adder. -/
theorem runTables_width (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (ht : Width K W table)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    Width K (W + family.length) (runTables masks target family selection table) := by
  induction family generalizing selection table W with
  | nil => simpa only [runTables, List.length_nil, Nat.add_zero] using ht
  | cons pair rest ih =>
    rcases pair with ⟨edge, weight⟩
    have he : weight.length ≤ W := hw (edge, weight) (by simp)
    have htail : ∀ pair ∈ rest, pair.2.length ≤ W + 1 := by
      intro pair hp
      exact (hw pair (by simp [hp])).trans (by omega)
    cases selection with
    | nil =>
      have h := ih [] table (W + 1) (width_mono ht (by omega)) htail
      simpa only [runTables, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h
    | cons selected selection =>
      let next := if eligible target edge selected then updatedTable masks table edge weight else table
      have hn : Width K (W + 1) next := by
        dsimp [next]
        split
        · exact updated_width masks table edge weight K W hm ht he
        · exact width_mono ht (by omega)
      have h := ih selection next (W + 1) hn htail
      simpa only [runTables, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h

end Sudoku.SmallCoverDPFamilyBounds
