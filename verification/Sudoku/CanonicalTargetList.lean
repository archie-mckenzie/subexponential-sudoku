import Sudoku.CanonicalTargetDriver

/-!
# Local correctness properties of canonical target streams

The callback's semantics are needed only for records in the supplied target
list. In particular these lemmas impose no behavior on malformed target
words outside the generated state basis. Payloads remain reversed, exactly
as emitted by the executing target iterator.
-/

namespace Sudoku.CanonicalTargetList

open OAI.Algorithms.SubexponentialSAT
open CanonicalTargetDriver

/-- Membership in the emitted record list, stated in the physical payload
orientation used by the iterator. -/
theorem recoveredRows_mem_iff (recover : Word → Option Word)
    (targets : Records) (row : Word) :
    row ∈ recoveredRows recover targets ↔
      ∃ target ∈ targets, recover target = some row.reverse := by
  constructor
  · intro hrow
    obtain ⟨target, ht, hmap⟩ := List.mem_filterMap.mp hrow
    cases h : recover target with
    | none =>
      simp only [h, Option.map_none] at hmap
      cases hmap
    | some bits =>
      simp only [h, Option.map_some, Option.some.injEq] at hmap
      refine ⟨target, ht, ?_⟩
      rw [← hmap, List.reverse_reverse]
      exact h
  · rintro ⟨target, ht, hr⟩
    apply List.mem_filterMap.mpr
    exact ⟨target, ht, by simp only [hr, Option.map_some, List.reverse_reverse]⟩

theorem reversed_mem_recoveredRows_iff (recover : Word → Option Word)
    (targets : Records) (mask : Word) :
    mask.reverse ∈ recoveredRows recover targets ↔
      ∃ target ∈ targets, recover target = some mask := by
  simpa only [List.reverse_reverse] using recoveredRows_mem_iff recover targets mask.reverse

/-- Local injectivity of successful recovery suffices for duplicate-free
records. No recovery premise is required outside `targets`. -/
theorem recoveredRows_nodup_of_injective_on (recover : Word → Option Word)
    (targets : Records) (ht : targets.Nodup)
    (hinj : ∀ left ∈ targets, ∀ right ∈ targets, ∀ mask,
      recover left = some mask → recover right = some mask → left = right) :
    (recoveredRows recover targets).Nodup := by
  revert ht hinj
  induction targets with
  | nil => intro _ _; simp only [recoveredRows, List.filterMap_nil, List.nodup_nil]
  | cons first rest ih =>
    intro ht hinj
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp ht
    have hr : (recoveredRows recover rest).Nodup :=
      ih hrest (fun left hl right hr mask hleft hright =>
        hinj left (List.mem_cons_of_mem _ hl) right (List.mem_cons_of_mem _ hr)
          mask hleft hright)
    cases h : recover first with
    | none => simpa only [recoveredRows, List.filterMap_cons, h, Option.map_none] using hr
    | some mask =>
      have hn : mask.reverse ∉ recoveredRows recover rest := by
        intro hm
        obtain ⟨other, ho, hother⟩ :=
          (reversed_mem_recoveredRows_iff recover rest mask).mp hm
        have heq := hinj first List.mem_cons_self other (List.mem_cons_of_mem _ ho)
          mask h hother
        exact hnot (heq.symm ▸ ho)
      simpa only [recoveredRows, List.filterMap_cons, h, Option.map_some] using
        List.nodup_cons.mpr ⟨hn, hr⟩

/-- A key recovering the target need only be correct on enumerated targets. -/
theorem recoveredRows_nodup_on (recover : Word → Option Word) (key : Word → Word)
    (targets : Records) (ht : targets.Nodup)
    (hkey : ∀ target ∈ targets, ∀ mask,
      recover target = some mask → key mask = target) :
    (recoveredRows recover targets).Nodup := by
  apply recoveredRows_nodup_of_injective_on recover targets ht
  intro left hl right hr mask hleft hright
  exact (hkey left hl mask hleft).symm.trans (hkey right hr mask hright)

/-- Physical stream after target iteration and the native cardinality filter.
Both stages reverse the order, so retained records have target-list order. -/
abbrev filteredRows (recover : Word → Option Word) (targets : Records) (ell : ℕ) : Records :=
  (((recoveredRows recover targets).reverse.filter
    (SqrtLog.SupportProgram.Filter.keep (ell + 1))).reverse)

theorem filtered_nodup_of_injective_on (recover : Word → Option Word)
    (targets : Records) (ht : targets.Nodup) (ell : ℕ)
    (hinj : ∀ left ∈ targets, ∀ right ∈ targets, ∀ mask,
      recover left = some mask → recover right = some mask → left = right) :
    (filteredRows recover targets ell).Nodup := by
  rw [filteredRows, filtered_order]
  exact (recoveredRows_nodup_of_injective_on recover targets ht hinj).filter _

theorem filtered_nodup_on (recover : Word → Option Word) (key : Word → Word)
    (targets : Records) (ht : targets.Nodup) (ell : ℕ)
    (hkey : ∀ target ∈ targets, ∀ mask,
      recover target = some mask → key mask = target) :
    (filteredRows recover targets ell).Nodup := by
  rw [filteredRows, filtered_order]
  exact (recoveredRows_nodup_on recover key targets ht hkey).filter _

/-- Membership after native cardinality filtering, still expressed as an
exact successful callback at one of the supplied targets. -/
theorem filtered_mem_iff (recover : Word → Option Word)
    (targets : Records) (ell : ℕ) (row : Word) :
    row ∈ filteredRows recover targets ell ↔
      ∃ target ∈ targets, recover target = some row.reverse ∧ row.count true ≤ ell := by
  have hk : SqrtLog.SupportProgram.Filter.keep (ell + 1) row =
      decide (row.count true ≤ ell) := by
    simpa only [List.reverse_reverse, List.count_reverse] using keep_iff ell row.reverse
  rw [filteredRows, filtered_order, List.mem_filter, hk, decide_eq_true_eq,
    recoveredRows_mem_iff]
  constructor
  · rintro ⟨⟨target, ht, hr⟩, hsize⟩
    exact ⟨target, ht, hr, hsize⟩
  · rintro ⟨target, ht, hr, hsize⟩
    exact ⟨⟨target, ht, hr⟩, hsize⟩

theorem reversed_mem_filtered_iff (recover : Word → Option Word)
    (targets : Records) (ell : ℕ) (mask : Word) :
    mask.reverse ∈ filteredRows recover targets ell ↔
      ∃ target ∈ targets, recover target = some mask ∧ mask.count true ≤ ell := by
  simpa only [List.reverse_reverse, List.count_reverse] using
    filtered_mem_iff recover targets ell mask.reverse

end Sudoku.CanonicalTargetList
