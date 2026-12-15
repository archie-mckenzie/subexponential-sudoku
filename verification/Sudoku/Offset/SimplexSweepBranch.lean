import Sudoku.Encoding
import Sudoku.SudokuInputIndices

/-! Branch on the first native requirement whose remaining degree exceeds
the cutoff. Each child keeps the chosen supplier and removes every other
supplier of that requirement. The initial mask may already enforce pins. -/
namespace Sudoku.Frontier.SimplexSweepBranch

open Finset InputIndices

variable {b : ℕ}

abbrev Mask (b : ℕ) := Finset (Candidate b)

def scan (A : Mask b) (k : ℕ) : Option (Requirement b) :=
  ((List.finRange (4 * b^4)).map (requirementEquiv b).symm).find? fun r =>
    decide (k < (A.filter fun a => r ∈ candidateEdge a).card)

def options (A : Mask b) (r : Requirement b) : List (Candidate b) :=
  (allCandidates b).filter fun a => decide (a ∈ A ∧ r ∈ candidateEdge a)

def keep (A : Mask b) (r : Requirement b) (a : Candidate b) : Mask b :=
  insert a (A.filter fun c => r ∉ candidateEdge c)

/-- Enumerate without deduplicating, to count even repeated leaves. -/
def leaves (k : ℕ) : ℕ → Mask b → List (Mask b)
  | 0, A => [A]
  | n+1, A =>
    match scan A k with
    | none => [A]
    | some r => (options A r).flatMap fun a => leaves k n (keep A r a)

def screen (B : Board b) (A : Mask b) : Mask b :=
  A.filter fun a => allowed B a = true

def branches (B : Board b) (A : Mask b) (k fuel : ℕ) : Finset (Mask b) :=
  (leaves k fuel (screen B A)).toFinset

variable {A H : Mask b} {r : Requirement b} {a : Candidate b}
  {k fuel : ℕ} {B : Board b} {f : Completion b}

theorem scan_some (found : scan A k = some r) :
    k < (A.filter fun c => r ∈ candidateEdge c).card := by
  unfold scan at found
  have hit := List.find?_some found
  exact of_decide_eq_true hit

theorem scan_none (done : scan A k = none) (s : Requirement b) :
    (A.filter fun c => s ∈ candidateEdge c).card ≤ k := by
  have listed : s ∈ (List.finRange (4 * b^4)).map (requirementEquiv b).symm :=
    List.mem_map.mpr ⟨requirementEquiv b s, List.mem_finRange _, Equiv.symm_apply_apply ..⟩
  exact le_of_not_gt fun h => (List.find?_eq_none.mp done s listed) (decide_eq_true h)

theorem mem_options : a ∈ options A r ↔ a ∈ A ∧ r ∈ candidateEdge a := by
  have listed : a ∈ allCandidates b :=
    List.mem_map.mpr ⟨candidateEquiv b a, List.mem_finRange _, Equiv.symm_apply_apply ..⟩
  simp [options, listed]

theorem keep_subset (h : a ∈ options A r) : keep A r a ⊆ A :=
  insert_subset (mem_options.mp h).1 (filter_subset ..)

/-- A chosen supplier takes the place of more than k placements. -/
theorem keep_decrease (found : scan A k = some r) (a : Candidate b) :
    (keep A r a).card + k ≤ A.card := by
  have partition := card_filter_add_card_filter_not (s := A) (fun c => r ∈ candidateEdge c)
  have big := scan_some found
  have small := card_insert_le a (A.filter fun c => r ∉ candidateEdge c)
  unfold keep
  omega

theorem leaves_subset (h : H ∈ leaves k fuel A) : H ⊆ A := by
  induction fuel generalizing A with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    exact Subset.rfl
  | succ n ih =>
    rw [leaves] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact Subset.rfl
    · obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp h
      exact (ih hp).trans (keep_subset ha)

theorem subset_screen (h : H ∈ branches B A k fuel) : H ⊆ screen B A :=
  leaves_subset (List.mem_toFinset.mp h)

theorem subset (h : H ∈ branches B A k fuel) : H ⊆ A :=
  (subset_screen h).trans (filter_subset ..)

theorem compatible (h : H ∈ branches B A k fuel) (ha : a ∈ H) : allowed B a = true :=
  (mem_filter.mp (subset_screen h ha)).2

theorem leaves_degree (size : A.card ≤ k * fuel) (h : H ∈ leaves k fuel A)
    (r : Requirement b) : (H.filter fun a => r ∈ candidateEdge a).card ≤ k := by
  induction fuel generalizing A with
  | zero =>
    have bound := (card_le_card ((filter_subset (fun a => r ∈ candidateEdge a) H).trans
      (leaves_subset h))).trans size
    exact bound.trans (by simp)
  | succ n ih =>
    rw [leaves] at h
    split at h
    · rename_i done
      obtain rfl := List.mem_singleton.mp h
      exact scan_none done r
    · rename_i s found
      obtain ⟨a, _, hp⟩ := List.mem_flatMap.mp h
      apply ih _ hp
      rw [Nat.mul_succ] at size
      have := keep_decrease found a
      omega

theorem degree_le (size : A.card ≤ k * fuel) (h : H ∈ branches B A k fuel)
    (r : Requirement b) : (H.filter fun a => r ∈ candidateEdge a).card ≤ k :=
  leaves_degree ((card_le_card (filter_subset ..)).trans size) (List.mem_toFinset.mp h) r

/-- Preservation is independent of the fuel. The exact-cover supplier
of the branching requirement specifies a child containing the same grid. -/
theorem leaves_preserve (k fuel : ℕ) (sol : IsSolution B f) (inside : candidateSet f ⊆ A) :
    ∃ H ∈ leaves k fuel A, candidateSet f ⊆ H := by
  induction fuel generalizing A with
  | zero => exact ⟨A, by simp [leaves], inside⟩
  | succ n ih =>
    rw [leaves]
    split
    · exact ⟨A, List.mem_singleton_self _, inside⟩
    · rename_i r _
      have cover := (isExactCover_iff_unique B _).mp
        ((candidateSet_isExactCover_iff B f).mpr sol)
      obtain ⟨a, ⟨ha, ra⟩, unique⟩ := cover.2 r
      have next : candidateSet f ⊆ keep A r a := by
        intro c hc
        apply mem_insert.mpr
        by_cases rc : r ∈ candidateEdge c
        · exact .inl (unique c ⟨hc, rc⟩)
        · exact .inr (mem_filter.mpr ⟨inside hc, rc⟩)
      obtain ⟨H, mem, sub⟩ := ih next
      exact ⟨H, List.mem_flatMap.mpr ⟨a, mem_options.mpr ⟨inside ha, ra⟩, mem⟩, sub⟩

theorem preserve_any (k fuel : ℕ) (sol : IsSolution B f) (inside : candidateSet f ⊆ A) :
    ∃ H ∈ branches B A k fuel, candidateSet f ⊆ H := by
  have screened : candidateSet f ⊆ screen B A := by
    intro a ha
    exact mem_filter.mpr ⟨inside ha, (allowed_eq_true ..).mpr
      (fun d clue => ((mem_candidateSet ..).mp ha).symm.trans (sol.1 _ _ clue))⟩
  obtain ⟨H, mem, sub⟩ := leaves_preserve k fuel sol screened
  exact ⟨H, List.mem_toFinset.mpr mem, sub⟩

theorem preserve (_size : A.card ≤ k * fuel) (sol : IsSolution B f)
    (inside : candidateSet f ⊆ A) : ∃ H ∈ branches B A k fuel, candidateSet f ⊆ H :=
  preserve_any k fuel sol inside

/-- Count recursive calls including every repeated visit to a mask. -/
def nodes (k : ℕ) : ℕ → Mask b → ℕ
  | 0, _ => 1
  | n+1, A =>
    match scan A k with
    | none => 1
    | some r => 1 + ((options A r).map fun a => nodes k n (keep A r a)).sum

theorem length_options (A : Mask b) (r : Requirement b) :
    (options A r).length ≤ b^6 := by
  unfold options
  exact (List.length_filter_le ..).trans_eq (allCandidates_length _)

theorem length_le_nodes (A : Mask b) (k fuel : ℕ) :
    (leaves k fuel A).length ≤ nodes k fuel A := by
  induction fuel generalizing A with
  | zero => simp [leaves, nodes]
  | succ n ih =>
    rw [leaves, nodes]
    split
    · simp
    · rename_i r _
      rw [List.length_flatMap]
      apply le_trans _ (Nat.le_add_left _ 1)
      induction options A r with
      | nil => simp
      | cons a xs h => exact Nat.add_le_add (ih _) h

theorem nodes_le (A : Mask b) (k fuel : ℕ) : nodes k fuel A ≤ (b^6 + 1)^fuel := by
  induction fuel generalizing A with
  | zero => simp [nodes]
  | succ n ih =>
    rw [nodes]
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · rename_i r _
      have count : ((options A r).map fun a => nodes k n (keep A r a)).sum ≤
          (options A r).length * (b^6 + 1)^n := by
        induction options A r with
        | nil => simp
        | cons a xs h => simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (ih (keep A r a)) h
      have bound := count.trans (Nat.mul_le_mul_right _ (length_options A r))
      have one : 1 ≤ (b^6 + 1)^n := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ', add_mul, one_mul]
      exact (Nat.add_le_add one bound).trans_eq (Nat.add_comm ..)

theorem card_le (B : Board b) (A : Mask b) (k fuel : ℕ) :
    (branches B A k fuel).card ≤ (b^6 + 1)^fuel :=
  (List.toFinset_card_le _).trans ((length_le_nodes ..).trans (nodes_le ..))

/-- Local charges count attempted degree tests with their mask scans.
Reserve the whole requirement list even when the search stops early.
A branching call also filters the global candidate list, then charges
one mask scan and one insertion per child. A leaf pays for emitting
its mask. These are list and predicate charges, excluding the optional
deduplication of the final enumeration. -/
def treeWork (k : ℕ) : ℕ → Mask b → ℕ
  | 0, A => A.card + 1
  | n+1, A =>
    4 * b^4 * (A.card + 1) +
      match scan A k with
      | none => A.card + 1
      | some r => (allCandidates b).length +
          ((options A r).map fun a => A.card + 1 + treeWork k n (keep A r a)).sum

/-- The parent-to-child charge is absorbed at the child. This also
leaves enough room at the root for inspecting all clue permissions. -/
theorem treeWork_le (A : Mask b) (k fuel : ℕ) :
    b^6 + 1 + treeWork k fuel A ≤ nodes k fuel A * ((4 * b^4 + 2) * (b^6 + 1)) := by
  induction fuel generalizing A with
  | zero =>
    have small : A.card ≤ b^6 := (card_le_univ _).trans_eq (card_candidate b)
    simp only [nodes, treeWork, one_mul]
    rw [add_mul (4 * b^4) 2]
    omega
  | succ n ih =>
    have small : A.card ≤ b^6 := (card_le_univ _).trans_eq (card_candidate b)
    have scanBound := Nat.mul_le_mul_left (4 * b^4) (Nat.add_le_add_right small 1)
    rw [treeWork, nodes]
    split
    · rw [one_mul, add_mul (4 * b^4) 2]
      have aux : b^6 + 1 + (4 * b^4 * (A.card + 1) + (A.card + 1)) ≤
          4 * b^4 * (b^6 + 1) + 2 * (b^6 + 1) := by omega
      exact aux
    · rename_i r _
      have children :
          ((options A r).map fun a => A.card + 1 + treeWork k n (keep A r a)).sum ≤
          ((options A r).map fun a => nodes k n (keep A r a)).sum *
            ((4 * b^4 + 2) * (b^6 + 1)) := by
        induction options A r with
        | nil => simp
        | cons a xs tail =>
          simp only [List.map_cons, List.sum_cons, add_mul _ _ ((4 * b^4 + 2) * (b^6 + 1))]
          exact Nat.add_le_add ((Nat.add_le_add_right (Nat.add_le_add_right small 1) _).trans
            (ih (keep A r a))) tail
      simp only [allCandidates_length, add_mul 1, one_mul]
      have localBound : b^6 + 1 + (4 * b^4 * (A.card + 1) + b^6) ≤
          (4 * b^4 + 2) * (b^6 + 1) := by
        rw [add_mul (4 * b^4) 2]
        omega
      exact (le_of_eq (by simp only [Nat.add_assoc])).trans (Nat.add_le_add localBound children)

def work (B : Board b) (A : Mask b) (k fuel : ℕ) : ℕ :=
  A.card + treeWork k fuel (screen B A)

theorem work_le (B : Board b) (A : Mask b) (k fuel : ℕ) :
    work B A k fuel ≤ (b^6 + 1)^fuel * ((4 * b^4 + 2) * (b^6 + 1)) := by
  have small : A.card ≤ b^6 := (card_le_univ _).trans_eq (card_candidate b)
  unfold work
  exact (Nat.add_le_add_right (small.trans (Nat.le_succ _)) _).trans
    ((treeWork_le ..).trans (Nat.mul_le_mul_right _ (nodes_le ..)))

end Sudoku.Frontier.SimplexSweepBranch
