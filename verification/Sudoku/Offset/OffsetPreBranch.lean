import Sudoku.Offset.OffsetPre

/-! Reversed physical mask records and the high-degree branching input.
A word reaching the decision subroutine is already reversed. All clue
restrictions are in the allowed set, so the sparse solver can use the
empty board. We need no correspondence between alternative tie-breaks
for different weighted sets of sparse containers. -/
namespace Sudoku.Frontier.OffsetPre

open Finset InputIndices SudokuContainerFormulas SimplexSweep SimplexSweepBranch
open PackedExceptionSchedule (ell degree)
open DigitMask (blank)

variable {b : ℕ}

def placements (C : Finset (Fin (b^6))) : Mask b :=
  C.image (candidateEquiv b).symm

theorem mem_placements (C : Finset (Fin (b^6))) (p : Candidate b) :
    p ∈ placements C ↔ candidateEquiv b p ∈ C := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    simpa using hi
  · exact fun h => mem_image.mpr ⟨_,h,Equiv.symm_apply_apply ..⟩

theorem card_placements (C : Finset (Fin (b^6))) :
    (placements C).card = C.card :=
  card_image_of_injective _ (candidateEquiv b).symm.injective

def feasible (A : Mask b) : Prop :=
  ∃ f : Completion b, IsSolution (blank b) f ∧ candidateSet f ⊆ A

theorem cover_iff (C : Finset (Fin (b^6))) :
    BoundedCover b C ↔ feasible (placements C) := by
  constructor
  · rintro ⟨chosen,hs,hn,hc⟩
    have hi : IsIndexedSmallCover (blank b) chosen :=
      ⟨DigitMask.all_available b chosen, hc, hn⟩
    have he := SetCoverReduction.isExactCover_of_smallCover (blank b) _
      ((indexedSmallCover_iff (blank b) chosen).mp hi)
    refine ⟨_,completionOfCover_isSolution (blank b) _ he,?_⟩
    rw [candidateSet_completionOfCover (blank b) _ he]
    exact image_subset_image hs
  · rintro ⟨f,hf,sub⟩
    let chosen := (candidateSet f).image (candidateEquiv b)
    have hsmall := (SetCoverReduction.isExactCover_iff_smallCover (blank b) _).mp
      ((candidateSet_isExactCover_iff (blank b) f).mpr hf)
    have hi : IsIndexedSmallCover (blank b) chosen := (indexedSmallCover_iff _ _).mpr (by
      simpa [chosen,image_image,Function.comp_def] using hsmall)
    refine ⟨chosen,?_,hi.2.2,hi.2.1⟩
    intro i h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_placements C p).mp (sub hp)

/-- The input to this function is the record in the orientation consumed by
the decision subroutine. It contains precisely one bit per candidate. -/
def start (b : ℕ) (w : List Bool) : Mask b :=
  placements (FinMaskSelection.decode (b^6) w)

def branchList (b : ℕ) (w : List Bool) : List (Mask b) :=
  SimplexSweepBranch.leaves (limit b) (depth b) (start b w)

theorem branch_cover_iff (b : ℕ) (w : List Bool) :
    BoundedCover b (FinMaskSelection.decode (b^6) w) ↔
      ∃ A ∈ branchList b w, feasible A := by
  rw [cover_iff]
  constructor
  · rintro ⟨f,sol,sub⟩
    obtain ⟨A,hA,ha⟩ := leaves_preserve (limit b) (depth b) sol sub
    exact ⟨A,hA,f,sol,ha⟩
  · rintro ⟨A,hA,f,sol,sub⟩
    exact ⟨f,sol,sub.trans (leaves_subset hA)⟩

theorem start_bound (b : ℕ) (w : List Bool)
    (sparse : scheduled b →
      (FinMaskSelection.decode (b^6) w).card ≤ 2*ell (size b)*degree (size b)) :
    (start b w).card ≤ limit b * depth b := by
  unfold depth
  split
  next h =>
    rw [start,card_placements]
    exact (sparse h).trans h.2
  next =>
    have hp : 1 ≤ limit b := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact (card_le_univ _).trans ((card_candidate b).le.trans (Nat.le_mul_of_pos_left _ hp))

theorem branch_degree {w : List Bool} {A : Mask b}
    (sparse : scheduled b →
      (FinMaskSelection.decode (b^6) w).card ≤ 2*ell (size b)*degree (size b))
    (ha : A ∈ branchList b w) (r : Requirement b) :
    (A.filter fun p => r ∈ candidateEdge p).card ≤ limit b :=
  leaves_degree (start_bound b w sparse) ha r

theorem branch_count (b : ℕ) (w : List Bool) :
    (branchList b w).length ≤ treeCap b :=
  (length_le_nodes ..).trans (nodes_le ..)

variable {ws : List (List Bool)} {mask : List Bool}
    (hf : decoded b ws = DigitMask.family b (ell (4*b^4)) mask)

include hf in
theorem record_degree {w : List Bool} (hw : w ∈ ws) {A : Mask b}
    (ha : A ∈ branchList b w.reverse) (r : Requirement b) :
    (A.filter fun p => r ∈ candidateEdge p).card ≤ limit b :=
  branch_degree (fun h => (DigitMask.record_bounds b _ (ell_pos _) h.1 mask ws hf w hw).2.le) ha r

include hf in
theorem disjunction :
    (∃ w ∈ ws, ∃ A ∈ branchList b w.reverse, feasible A) ↔
      NativeSudokuDecision.answer b mask = true :=
  DigitMask.disjunction_iff b _ (ell_pos _) mask ws hf _
    (fun w _ => (branch_cover_iff b w.reverse).symm)

end Sudoku.Frontier.OffsetPre
