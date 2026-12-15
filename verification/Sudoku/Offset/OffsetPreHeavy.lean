import Sudoku.Offset.OffsetPreBranch

/-! One simultaneous choice for all high-degree requirements. For each
choice, filter twice. Keep the light placements and the guessed witnesses,
then delete all placements still using an overloaded requirement. The second
pass guarantees the degree promise on every possible sequence. -/
namespace Sudoku.Frontier.OffsetPre

open Finset InputIndices SimplexSweepBranch
variable {b k n : ℕ}

def load (A : Mask b) (r : Requirement b) := (A.filter fun p => r ∈ candidateEdge p).card

def light (k : ℕ) (A : Mask b) (p : Candidate b) : Prop :=
  ∀ r : Requirement b, r ∈ candidateEdge p → load A r ≤ k

instance (k : ℕ) (A : Mask b) (p : Candidate b) : Decidable (light k A p) := by
  unfold light
  infer_instance

def heavy (k : ℕ) (A : Mask b) := univ.filter fun r => k < load A r

theorem total_load (A : Mask b) : ∑ r, load A r = 4 * A.card := by
  calc
    _ = ∑ r : Requirement b, ∑ p ∈ A, if r ∈ candidateEdge p then 1 else 0 := by
      simp [load, sum_boole]
    _ = ∑ p ∈ A, ∑ r : Requirement b, if r ∈ candidateEdge p then 1 else 0 := sum_comm
    _ = _ := by simp [mul_comm]

theorem heavy_bound (A : Mask b) (hk : 0 < k) (ha : A.card ≤ k*n) :
    (heavy k A).card ≤ 4*n := by
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ = ∑ _r ∈ heavy k A, k := by simp
    _ ≤ ∑ r ∈ heavy k A, load A r := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ ∑ r, load A r := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 4 * A.card := total_load A
    _ ≤ 4 * (k*n) := Nat.mul_le_mul_left _ ha
    _ = _ := by ring

def firstPass (k : ℕ) (A W : Mask b) :=
  A.filter fun p => light k A p ∨ p ∈ W

def secondPass (k : ℕ) (A : Mask b) := A.filter (light k A)

def thin (k : ℕ) (A W : Mask b) := secondPass k (firstPass k A W)

theorem thin_degree (k : ℕ) (A W : Mask b) (r : Requirement b) :
    load (thin k A W) r ≤ k := by
  let T := firstPass k A W
  change ((T.filter (light k T)).filter fun p => r ∈ candidateEdge p).card ≤ k
  by_cases h : load T r ≤ k
  · exact (card_le_card (filter_subset_filter _ (filter_subset _ T))).trans h
  · have e : ((T.filter (light k T)).filter fun p => r ∈ candidateEdge p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,pr⟩ := mem_filter.mp hp
      exact h ((mem_filter.mp hp).2 r pr)
    simp [e]

theorem thin_subset (k : ℕ) (A W : Mask b) : thin k A W ⊆ A :=
  (filter_subset ..).trans (filter_subset ..)

theorem thin_preserves {A : Mask b} (hk : 0 < k) (ha : A.card ≤ k*n)
    (f : Completion b) (sol : IsSolution (DigitMask.blank b) f)
    (sub : candidateSet f ⊆ A) :
    ∃ W : Mask b, W.card ≤ 4*n ∧ candidateSet f ⊆ thin k A W := by
  have cover := (isExactCover_iff_unique (DigitMask.blank b) _).mp
    ((candidateSet_isExactCover_iff _ _).mpr sol)
  choose supply hs hu using cover.2
  let W := (heavy k A).image supply
  let T := firstPass k A W
  have subset : W ⊆ candidateSet f := by
    intro p hp
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact (hs r).1
  have included : candidateSet f ⊆ T := by
    intro p hp
    refine mem_filter.mpr ⟨sub hp,?_⟩
    by_cases h : light k A p
    · exact .inl h
    unfold light at h
    push Not at h
    obtain ⟨r,pr,big⟩ := h
    exact .inr (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,big⟩,(hu r p ⟨hp,pr⟩).symm⟩)
  have small (r : Requirement b) : load T r ≤ k := by
    by_cases h : load A r ≤ k
    · exact (card_le_card (filter_subset_filter _ (filter_subset _ A))).trans h
    have one : T.filter (fun p => r ∈ candidateEdge p) ⊆ {supply r} := by
      intro p hp
      obtain ⟨hp,pr⟩ := mem_filter.mp hp
      have picked : p ∈ W := (mem_filter.mp hp).2.resolve_left fun l => h (l r pr)
      exact mem_singleton.mpr (hu r p ⟨subset picked,pr⟩)
    exact (card_le_card one).trans (by rw [card_singleton]; exact hk)
  exact ⟨W,card_image_le.trans (heavy_bound A hk ha),
    fun p hp => mem_filter.mpr ⟨included hp,fun r _ => small r⟩⟩

end Sudoku.Frontier.OffsetPre
