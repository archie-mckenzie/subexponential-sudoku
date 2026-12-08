import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Range

/-!
# Stable indices of a recovery membership mask

The decoder uses the position of each bit as its permanent candidate index.
Clearing a bit therefore erases that index; it never renumbers later records.
All definitions in this module are executable finite-list operations.
-/

namespace Sudoku.RecoveryProgramMask

/-- Decode a mask with its first bit assigned the given permanent index. -/
def selectedFrom (offset : ℕ) : List Bool → Finset ℕ
  | [] => ∅
  | bit :: tail =>
    if bit then insert offset (selectedFrom (offset + 1) tail)
    else selectedFrom (offset + 1) tail

def selected (mask : List Bool) : Finset ℕ := selectedFrom 0 mask

theorem mem_selectedFrom_bounds {offset index : ℕ} {mask : List Bool}
    (h : index ∈ selectedFrom offset mask) :
    offset ≤ index ∧ index < offset + mask.length := by
  induction mask generalizing offset with
  | nil => simp [selectedFrom] at h
  | cons bit tail ih =>
    cases bit with
    | false =>
      simp only [selectedFrom, Bool.false_eq_true, ↓reduceIte] at h
      have hb := ih h
      simp only [List.length_cons]
      omega
    | true =>
      simp only [selectedFrom, ↓reduceIte, Finset.mem_insert] at h
      rcases h with rfl | h
      · simp only [List.length_cons]
        omega
      · have hb := ih h
        simp only [List.length_cons]
        omega

theorem mem_selected_lt_length {index : ℕ} {mask : List Bool}
    (h : index ∈ selected mask) : index < mask.length := by
  simpa only [Nat.zero_add] using (mem_selectedFrom_bounds h).2

theorem selected_subset_range (mask : List Bool) :
    selected mask ⊆ Finset.range mask.length := by
  intro index h
  exact Finset.mem_range.mpr (mem_selected_lt_length h)

theorem selectedFrom_append (offset : ℕ) (left right : List Bool) :
    selectedFrom offset (left ++ right) =
      selectedFrom offset left ∪ selectedFrom (offset + left.length) right := by
  induction left generalizing offset with
  | nil => simp [selectedFrom]
  | cons bit tail ih =>
    cases bit <;> ext index <;>
      simp [selectedFrom, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, or_assoc]

theorem offset_notMem_tail (offset : ℕ) (tail : List Bool) :
    offset ∉ selectedFrom (offset + 1) tail := by
  intro h
  have hb := (mem_selectedFrom_bounds h).1
  omega

theorem mem_selectedFrom_head (offset : ℕ) (bit : Bool) (tail : List Bool) :
    offset ∈ selectedFrom offset (bit :: tail) ↔ bit = true := by
  cases bit <;> simp [selectedFrom, offset_notMem_tail]

theorem erase_selectedFrom_head (offset : ℕ) (bit : Bool) (tail : List Bool) :
    (selectedFrom offset (bit :: tail)).erase offset =
      selectedFrom (offset + 1) tail := by
  cases bit <;> simp [selectedFrom, offset_notMem_tail]

/-- The fixed-position false-bit query is exactly a finite-set deletion. -/
theorem selected_query (prefixRev tail : List Bool) (head : Bool) :
    selected (prefixRev.reverse ++ false :: tail) =
      (selected (prefixRev.reverse ++ head :: tail)).erase prefixRev.length := by
  have hp : prefixRev.length ∉ selectedFrom 0 prefixRev.reverse := by
    intro h
    have hb := (mem_selectedFrom_bounds h).2
    simp only [List.length_reverse, Nat.zero_add] at hb
    omega
  have ht := offset_notMem_tail prefixRev.length tail
  cases head <;>
    simp [selected, selectedFrom_append, selectedFrom, Finset.erase_union_distrib, hp, ht]

/-- Updating the bit after an oracle answer keeps all original positions. -/
theorem selected_next (prefixRev tail : List Bool) (head answer : Bool) :
    selected (prefixRev.reverse ++ (if answer then false else head) :: tail) =
      if answer then
        (selected (prefixRev.reverse ++ head :: tail)).erase prefixRev.length
      else selected (prefixRev.reverse ++ head :: tail) := by
  cases answer with
  | false => rfl
  | true => exact selected_query prefixRev tail head

theorem selected_membership_lt {index : ℕ} {mask : List Bool}
    (h : index ∈ selected mask) : index < mask.length := mem_selected_lt_length h

/-- At a fixed length, the selected positions determine every mask bit. -/
theorem selectedFrom_injective_of_length {offset : ℕ} {left right : List Bool}
    (hlength : left.length = right.length)
    (hselected : selectedFrom offset left = selectedFrom offset right) : left = right := by
  induction left generalizing offset right with
  | nil =>
    have hr : right = [] := List.length_eq_zero_iff.mp (by simpa using hlength.symm)
    exact hr.symm
  | cons head tail ih =>
    cases right with
    | nil => simp at hlength
    | cons other rest =>
      have hhead : head = true ↔ other = true := by
        rw [← mem_selectedFrom_head offset head tail,
          ← mem_selectedFrom_head offset other rest, hselected]
      have heq : head = other := by
        cases head <;> cases other <;> simp_all
      subst other
      have ht : selectedFrom (offset + 1) tail = selectedFrom (offset + 1) rest := by
        have h := congrArg (fun s : Finset ℕ => s.erase offset) hselected
        simpa only [erase_selectedFrom_head] using h
      have hl : tail.length = rest.length := by simpa using hlength
      exact congrArg (List.cons head) (ih hl ht)

theorem selected_injective_of_length {left right : List Bool}
    (hlength : left.length = right.length) (hselected : selected left = selected right) :
    left = right := selectedFrom_injective_of_length hlength hselected

/-- Pointwise clearing of bits only removes permanent indices. -/
theorem selectedFrom_subset_of_forall₂ {offset : ℕ} {left right : List Bool}
    (h : List.Forall₂ (fun a b : Bool => a = true → b = true) left right) :
    selectedFrom offset left ⊆ selectedFrom offset right := by
  induction h generalizing offset with
  | nil => exact Finset.Subset.refl _
  | @cons a b left right hab htail ih =>
    cases a <;> cases b
    · exact ih
    · exact (ih (offset := offset + 1)).trans (Finset.subset_insert _ _)
    · simp at hab
    · exact Finset.insert_subset_insert _ (ih (offset := offset + 1))

theorem selected_subset_of_forall₂ {left right : List Bool}
    (h : List.Forall₂ (fun a b : Bool => a = true → b = true) left right) :
    selected left ⊆ selected right := selectedFrom_subset_of_forall₂ h

/-- Membership at a known position is exactly that position's Boolean bit. -/
theorem mem_selectedFrom_at (offset : ℕ) (mask : List Bool) (index : ℕ)
    (hindex : index < mask.length) :
    offset + index ∈ selectedFrom offset mask ↔ mask[index] = true := by
  induction mask generalizing offset index with
  | nil => simp at hindex
  | cons bit tail ih =>
    cases index with
    | zero => simpa using mem_selectedFrom_head offset bit tail
    | succ index =>
      have hi : index < tail.length := by simpa using hindex
      have hne : offset + (index + 1) ≠ offset := by omega
      have hne' : (offset + 1) + index ≠ offset := by omega
      have heq : offset + (index + 1) = (offset + 1) + index := by omega
      have htail := ih (offset + 1) index hi
      cases bit with
      | false =>
        simpa only [selectedFrom, Bool.false_eq_true, ↓reduceIte,
          List.getElem_cons_succ, heq] using htail
      | true =>
        simpa only [selectedFrom, ↓reduceIte, Finset.mem_insert, hne, hne', false_or,
          List.getElem_cons_succ, heq] using htail

theorem mem_selected_at (mask : List Bool) (index : ℕ)
    (hindex : index < mask.length) :
    index ∈ selected mask ↔ mask[index] = true := by
  simpa only [selected, Nat.zero_add] using mem_selectedFrom_at 0 mask index hindex

/-- Encode a finite family with the same fixed ambient candidate count. -/
def maskOf (count : ℕ) (chosen : Finset ℕ) : List Bool :=
  (List.range count).map (fun index => decide (index ∈ chosen))

@[simp] theorem maskOf_length (count : ℕ) (chosen : Finset ℕ) :
    (maskOf count chosen).length = count := by simp [maskOf]

/-- Encoding two families with the same ambient size preserves inclusion
pointwise, without compressing or renumbering either family. -/
theorem maskOf_subset (count : ℕ) {left right : Finset ℕ} (h : left ⊆ right) :
    List.Forall₂ (fun a b : Bool => a = true → b = true)
      (maskOf count left) (maskOf count right) := by
  simp only [maskOf, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same, decide_eq_true_eq]
  intro index _ hindex
  exact h hindex

theorem maskOf_selected (mask : List Bool) : maskOf mask.length (selected mask) = mask := by
  apply List.ext_getElem (by simp)
  intro index hleft hright
  simp only [maskOf, List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using mem_selected_at mask index hright

theorem selected_maskOf (count : ℕ) (chosen : Finset ℕ)
    (hbound : ∀ index ∈ chosen, index < count) :
    selected (maskOf count chosen) = chosen := by
  ext index
  constructor
  · intro h
    have hi : index < (maskOf count chosen).length := mem_selected_lt_length h
    have hbit := (mem_selected_at (maskOf count chosen) index hi).mp h
    simpa [maskOf] using hbit
  · intro h
    have hi : index < (maskOf count chosen).length := by simpa using hbound index h
    apply (mem_selected_at (maskOf count chosen) index hi).mpr
    simp [maskOf, h]

end Sudoku.RecoveryProgramMask
