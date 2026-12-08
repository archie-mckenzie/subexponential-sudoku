import Sudoku.SmallCoverDPFamilyProgram
import Sudoku.SmallCoverDPInitializeProgram
import Sudoku.SmallCoverDPCapped
import Sudoku.SmallCoverMaskSemantics

/-!
# Meaning of the concrete binary family loop

Candidate identities are supplied by the caller and retained throughout all
membership restrictions. The machine scans them in their original order and
prepends each accepted candidate to the recurrence's processed list. Its
final word is therefore the exact capped recurrence on the reverse of the
selected eligible list, including any high zero padding left by addition.
-/

namespace Sudoku.SmallCoverDPFamilySemantics

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilyProgram

variable {E : Type*} [DecidableEq E] {N : ℕ}

abbrev mask (s : Finset (Fin N)) : List Bool := PreprocessingBits.mask id s

def masks (states : List (Finset (Fin N))) : List (List Bool) := states.map mask

/-- No ranking or reindexing takes place: every runtime record keeps the
edge and the binary weight of its original candidate identity. -/
def records (edge : E → Finset (Fin N)) (weight : E → List Bool)
    (family : List E) : List (List Bool × List Bool) :=
  family.map (fun e => (mask (edge e), weight e))

def selected (target : Finset (Fin N)) (edge : E → Finset (Fin N)) :
    List E → List Bool → List E
  | [], _ => []
  | _ :: _, [] => []
  | e :: rest, bit :: bits =>
      if bit = true ∧ edge e ⊆ target then e :: selected target edge rest bits
      else selected target edge rest bits

@[simp] theorem selected_nil (target : Finset (Fin N)) (edge : E → Finset (Fin N))
    (family : List E) : selected target edge family [] = [] := by
  cases family <;> rfl

theorem selected_sublist (target : Finset (Fin N)) (edge : E → Finset (Fin N))
    (family : List E) (bits : List Bool) : (selected target edge family bits).Sublist family := by
  induction family generalizing bits with
  | nil => simp [selected]
  | cons e rest ih =>
      cases bits with
      | nil => simp [selected]
      | cons bit bits =>
          by_cases h : bit = true ∧ edge e ⊆ target
          · simpa [selected, h] using (ih bits).cons_cons e
          · simpa [selected, h] using (ih bits).cons e

theorem selected_mem_subset (target : Finset (Fin N)) (edge : E → Finset (Fin N))
    (family : List E) (bits : List Bool) (e : E)
    (he : e ∈ selected target edge family bits) : edge e ⊆ target := by
  induction family generalizing bits with
  | nil => simp [selected] at he
  | cons first rest ih =>
      cases bits with
      | nil => simp [selected] at he
      | cons bit bits =>
          by_cases h : bit = true ∧ edge first ⊆ target
          · have hmem : e = first ∨ e ∈ selected target edge rest bits := by
              simpa only [selected, if_pos h, List.mem_cons] using he
            exact hmem.elim (fun heq => by simpa only [heq] using h.2)
              (fun htail => ih bits htail)
          · simp only [selected, h, ite_false] at he
            exact ih bits he

theorem eligible_mask_iff (target edge : Finset (Fin N)) (bit : Bool) :
    eligible (mask target) (mask edge) bit = true ↔ bit = true ∧ edge ⊆ target := by
  exact SmallCoverDPEdgeFilter.accepts_mask_iff bit edge target

/-- Graph invariant for an actual keyed table. Equality is equality of the
whole binary word, not merely equality after decoding its integer value. -/
def Represents (sentinel : List Bool) (edge : E → Finset (Fin N))
    (weight : E → List Bool) (states : List (Finset (Fin N))) (processed : List E)
    (table : List (List Bool × List Bool)) : Prop :=
  ∀ s ∈ states, table.lookup (mask s) =
    some (SmallCoverDPCapped.wordValue sentinel edge weight processed s)

def initialTable (sentinel : List Bool) (states : List (Finset (Fin N))) :
    List (List Bool × List Bool) :=
  (masks states).reverse.map (fun key =>
    (key, SmallCoverDPInitializeProgram.initial sentinel key))

@[simp] theorem masks_length (states : List (Finset (Fin N))) :
    (masks states).length = states.length := by simp [masks]

@[simp] theorem initialTable_length (sentinel : List Bool)
    (states : List (Finset (Fin N))) :
    (initialTable sentinel states).length = states.length := by simp [initialTable]

/-- The semantic graph and difference closure supply precisely the finite
key-existence hypotheses required by the executing row program. -/
theorem represents_validMask (sentinel : List Bool) (edge : E → Finset (Fin N))
    (weight : E → List Bool) (states : List (Finset (Fin N)))
    (processed : List E) (table : List (List Bool × List Bool)) (e : E)
    (htable : Represents sentinel edge weight states processed table)
    (hclosed : ∀ s ∈ states, s \ edge e ∈ states) :
    ∀ key ∈ masks states,
      SmallCoverDPRowExecution.ValidMask table (mask (edge e)) key := by
  intro key hk
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
  refine ⟨by simp [mask],
    SmallCoverDPCapped.wordValue sentinel edge weight processed s,
    SmallCoverDPCapped.wordValue sentinel edge weight processed (s \ edge e),
    htable s hs, ?_⟩
  have h := htable (s \ edge e) (hclosed s hs)
  simpa only [SmallCoverDPCellProgram.differenceWord, mask,
    PreprocessingBits.mask_difference] using h

theorem initial_mask (sentinel : List Bool) (s : Finset (Fin N)) :
    SmallCoverDPInitializeProgram.initial sentinel (mask s) =
      if s = ∅ then [] else sentinel := by
  by_cases hs : s = ∅
  · have hz : CounterPrograms.isZero (mask s) = true :=
      (SmallCoverMaskSemantics.mask_zero_iff s).mpr hs
    unfold SmallCoverDPInitializeProgram.initial
    rw [if_pos hz, if_pos hs]
  · have hz : CounterPrograms.isZero (mask s) = false := by
      cases h : CounterPrograms.isZero (mask s) with
      | false => rfl
      | true => exact False.elim (hs ((SmallCoverMaskSemantics.mask_zero_iff s).mp h))
    have hnz : ¬ CounterPrograms.isZero (mask s) = true := by rw [hz]; decide
    unfold SmallCoverDPInitializeProgram.initial
    rw [if_neg hnz, if_neg hs]

theorem initial_represents (sentinel : List Bool) (edge : E → Finset (Fin N))
    (weight : E → List Bool) (states : List (Finset (Fin N))) :
    Represents sentinel edge weight states [] (initialTable sentinel states) := by
  intro s hs
  have hm : mask s ∈ (masks states).reverse := by
    have h : mask s ∈ masks states := List.mem_map.mpr ⟨s, hs, rfl⟩
    simpa using h
  have hlookup := AssociativeTableLookup.lookup_graph (id : List Bool → List Bool)
    Function.injective_id (masks states).reverse
    (SmallCoverDPInitializeProgram.initial sentinel) (mask s) hm
  simpa [initialTable, Function.id_def, initial_mask, SmallCoverDPCapped.wordValue] using hlookup

theorem update_represents (sentinel : List Bool) (edge : E → Finset (Fin N))
    (weight : E → List Bool) (states : List (Finset (Fin N)))
    (processed : List E) (table : List (List Bool × List Bool)) (e : E)
    (htable : Represents sentinel edge weight states processed table)
    (hclosed : ∀ s ∈ states, s \ edge e ∈ states) :
    Represents sentinel edge weight states (e :: processed)
      (updatedTable (masks states) table (mask (edge e)) (weight e)) := by
  intro s hs
  have hm : mask s ∈ masks states := List.mem_map.mpr ⟨s, hs, rfl⟩
  have hread := SmallCoverDPRowExecution.updatedTable_lookup (masks states) table
    (mask (edge e)) (weight e) (mask s) hm
  have hx := htable s hs
  have hy := htable (s \ edge e) (hclosed s hs)
  have hd : SmallCoverDPCellProgram.differenceWord (mask s) (mask (edge e)) =
      mask (s \ edge e) := PreprocessingBits.mask_difference id s (edge e)
  change (updatedTable (masks states) table (mask (edge e)) (weight e)).lookup (mask s) = _
  have hread' : (updatedTable (masks states) table (mask (edge e)) (weight e)).lookup (mask s) =
      some (SmallCoverDPCellProgram.result table (mask (edge e)) (weight e) (mask s)) := by
    simpa only [SmallCoverDPFamilyProgram.updatedTable,
      SmallCoverDPRowExecution.updatedTable] using hread
  rw [hread']
  simp [SmallCoverDPCellProgram.result, hx, hd, hy, SmallCoverDPCellProgram.chosenWord,
    SmallCoverDPCapped.wordValue]

/-- Processing more immutable candidate records preserves the exact-word
graph invariant. Selection changes only the accepted candidate list. -/
theorem runTables_represents (sentinel : List Bool) (edge : E → Finset (Fin N))
    (weight : E → List Bool) (states : List (Finset (Fin N)))
    (target : Finset (Fin N)) (family : List E) (bits : List Bool)
    (processed : List E) (table : List (List Bool × List Bool))
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htable : Represents sentinel edge weight states processed table) :
    Represents sentinel edge weight states
      ((selected target edge family bits).reverse ++ processed)
      (runTables (masks states) (mask target) (records edge weight family) bits table) := by
  induction family generalizing bits processed table with
  | nil => simpa [records, runTables, selected] using htable
  | cons e rest ih =>
      have htail : ∀ a ∈ rest, ∀ s ∈ states, s \ edge a ∈ states := by
        intro a ha s hs
        exact hclosed a (by simp [ha]) s hs
      cases bits with
      | nil =>
          simpa [records, runTables, selected_nil] using ih [] processed table htail htable
      | cons bit bits =>
          by_cases htake : bit = true ∧ edge e ⊆ target
          · have hbit : bit = true := htake.1
            subst bit
            have he : eligible (mask target) (mask (edge e)) true = true :=
              (eligible_mask_iff target (edge e) true).mpr htake
            have hu := update_represents sentinel edge weight states processed table e htable
              (hclosed e (by simp))
            have hrun := ih bits (e :: processed)
              (updatedTable (masks states) table (mask (edge e)) (weight e)) htail hu
            simpa [records, runTables, selected, htake, he, List.reverse_cons,
              List.append_assoc] using hrun
          · have he : eligible (mask target) (mask (edge e)) bit = false := by
              cases h : eligible (mask target) (mask (edge e)) bit with
              | false => rfl
              | true => exact False.elim (htake ((eligible_mask_iff target (edge e) bit).mp h))
            simpa [records, runTables, selected, htake, he] using
              ih bits processed table htail htable

/-- Exact physical table-word correspondence from the actual initializer's
record representation through the complete family processing order. -/
theorem final_lookup (sentinel : List Bool) (edge : E → Finset (Fin N))
    (weight : E → List Bool) (states : List (Finset (Fin N)))
    (target : Finset (Fin N)) (family : List E) (bits : List Bool)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (s : Finset (Fin N)) (hs : s ∈ states) :
    (runTables (masks states) (mask target) (records edge weight family) bits
      (initialTable sentinel states)).lookup (mask s) =
        some (SmallCoverDPCapped.wordValue sentinel edge weight
          (selected target edge family bits).reverse s) := by
  have h := runTables_represents sentinel edge weight states target family bits []
    (initialTable sentinel states) hclosed (initial_represents sentinel edge weight states)
  simpa using h s hs

theorem final_word (sentinel : List Bool) (edge : E → Finset (Fin N))
    (weight : E → List Bool) (states : List (Finset (Fin N)))
    (target : Finset (Fin N)) (family : List E) (bits : List Bool)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) :
    ((runTables (masks states) (mask target) (records edge weight family) bits
      (initialTable sentinel states)).lookup (mask target)).getD [] =
        SmallCoverDPCapped.wordValue sentinel edge weight
          (selected target edge family bits).reverse target := by
  rw [final_lookup sentinel edge weight states target family bits hclosed target htarget]
  rfl

/-- A budget comparison on the actual output word decides the original
weighted-cover question whenever the budget is below the infinity sentinel. -/
theorem final_correct (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (budget : ℕ)
    (hbudget : budget < BinaryArithmetic.toNat sentinel) :
    BinaryArithmetic.toNat
      (((runTables (masks states) (mask target) (records edge words family) bits
        (initialTable sentinel states)).lookup (mask target)).getD []) ≤ budget ↔
      ∃ chosen : List E, chosen.Sublist (selected target edge family bits).reverse ∧
        target ⊆ SmallCoverDP.covered edge chosen ∧ SmallCoverDP.cost weight chosen ≤ budget := by
  rw [final_word sentinel edge words states target family bits hclosed htarget]
  exact SmallCoverDPCapped.wordValue_correct sentinel edge words weight hweight
    (selected target edge family bits).reverse target budget hbudget

end Sudoku.SmallCoverDPFamilySemantics
