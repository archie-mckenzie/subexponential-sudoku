import Sudoku.SmallCoverDP
import Sudoku.CanonicalCover

/-!
# Dynamic-programming membership in the canonical-cover family

To test whether a chosen subfamily is canonical, restrict available sets to
its union and run the small-universe weighted cover DP. Equality with the
chosen weight is exactly canonicality. The counted operations belong to the
materialized DP; input filtering, weight arithmetic, and finite-set costs
are not assigned bit-machine costs in this module.
-/

namespace Sudoku.SmallCoverCanonical

open scoped BigOperators

variable {E U : Type*} [DecidableEq E] [DecidableEq U]

theorem covered_toFinset (edge : E → Finset U) (chosen : List E) :
    SmallCoverDP.covered edge chosen = CanonicalCover.covered edge chosen.toFinset := by
  induction chosen with
  | nil => simp [SmallCoverDP.covered, CanonicalCover.covered]
  | cons e es ih =>
    simp [SmallCoverDP.covered, CanonicalCover.covered, ih]

theorem cost_toFinset (weight : E → ℕ) (chosen : List E) (hnodup : chosen.Nodup) :
    SmallCoverDP.cost weight chosen = CanonicalCover.cost weight chosen.toFinset := by
  induction chosen with
  | nil => simp [SmallCoverDP.cost, CanonicalCover.cost]
  | cons e es ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp hnodup
    simpa [SmallCoverDP.cost, CanonicalCover.cost, hne] using
      congrArg (fun n => weight e + n) (ih htail)

/-- A finite subfamily has a duplicate-free sublist in the input order. -/
theorem exists_sublist (available chosen : Finset E) (hsub : chosen ⊆ available) :
    ∃ xs : List E, xs.Sublist available.toList ∧ xs.toFinset = chosen := by
  let xs := available.toList.filter (fun e => e ∈ chosen)
  refine ⟨xs, List.filter_sublist, ?_⟩
  ext e
  simp only [xs, List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

/-- Finset formulation of the actual DP's correctness theorem. -/
theorem solve_finset_correct (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) (budget : ℕ) :
    (SmallCoverDP.solve target edge weight available.toList).1 ≤ (budget : ℕ∞) ↔
      ∃ chosen ⊆ available, target ⊆ CanonicalCover.covered edge chosen ∧
        CanonicalCover.cost weight chosen ≤ budget := by
  rw [SmallCoverDP.solve_correct]
  constructor
  · rintro ⟨xs, hs, hc, hw⟩
    refine ⟨xs.toFinset, ?_, ?_, ?_⟩
    · intro e he
      exact Finset.mem_toList.mp (hs.subset (List.mem_toFinset.mp he))
    · rwa [covered_toFinset] at hc
    · rwa [cost_toFinset weight xs ((Finset.nodup_toList available).sublist hs)] at hw
  · rintro ⟨chosen, hs, hc, hw⟩
    obtain ⟨xs, hxs, heq⟩ := exists_sublist available chosen hs
    refine ⟨xs, hxs, ?_, ?_⟩
    · simpa only [covered_toFinset, heq] using hc
    · simpa only [cost_toFinset weight xs ((Finset.nodup_toList available).sublist hxs),
        heq] using hw

/-- Only sets contained in the target can occur in a cover whose union is
exactly that target. -/
def restricted (available : Finset E) (edge : E → Finset U) (target : Finset U) :
    Finset E := available.filter (fun e => edge e ⊆ target)

theorem subset_restricted_of_covered_eq (available chosen : Finset E)
    (edge : E → Finset U) (target : Finset U) (hs : chosen ⊆ available)
    (heq : CanonicalCover.covered edge chosen = target) :
    chosen ⊆ restricted available edge target := by
  intro e he
  refine Finset.mem_filter.mpr ⟨hs he, ?_⟩
  intro u hu
  rw [← heq]
  exact Finset.mem_biUnion.mpr ⟨e, he, hu⟩

theorem covered_subset_of_restricted (available chosen : Finset E)
    (edge : E → Finset U) (target : Finset U)
    (hs : chosen ⊆ restricted available edge target) :
    CanonicalCover.covered edge chosen ⊆ target := by
  intro u hu
  obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu
  exact (Finset.mem_filter.mp (hs he)).2 hue

theorem solve_restricted_correct (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) (budget : ℕ) :
    (SmallCoverDP.solve target edge weight (restricted available edge target).toList).1 ≤
        (budget : ℕ∞) ↔
      ∃ chosen ⊆ available, CanonicalCover.covered edge chosen = target ∧
        CanonicalCover.cost weight chosen ≤ budget := by
  rw [solve_finset_correct]
  constructor
  · rintro ⟨chosen, hs, hc, hw⟩
    exact ⟨chosen, hs.trans (Finset.filter_subset _ _),
      Finset.Subset.antisymm (covered_subset_of_restricted available chosen edge target hs) hc,
      hw⟩
  · rintro ⟨chosen, hs, hc, hw⟩
    exact ⟨chosen, subset_restricted_of_covered_eq available chosen edge target hs hc,
      hc.ge, hw⟩

/-- The concrete small-universe DP call for one canonicality query. -/
noncomputable def query (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) : ℕ∞ × ℕ :=
  let target := CanonicalCover.covered edge chosen
  SmallCoverDP.solve target edge weight (restricted available edge target).toList

/-- Canonicality is checked by equality with a computed optimum, with no
canonical-cover oracle or generic-position assumption. -/
theorem canonical_iff_query (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) :
    CanonicalCover.IsCanonical available edge weight chosen ↔
      chosen ⊆ available ∧
        (query available edge weight chosen).1 = (CanonicalCover.cost weight chosen : ℕ∞) := by
  constructor
  · intro hc
    refine ⟨hc.1, ?_⟩
    have hle : (query available edge weight chosen).1 ≤
        (CanonicalCover.cost weight chosen : ℕ∞) :=
      (solve_restricted_correct _ edge weight available _).mpr ⟨chosen, hc.1, rfl, le_rfl⟩
    obtain ⟨n, hn, _⟩ := ENat.le_natCast_iff.mp hle
    have hnle : (query available edge weight chosen).1 ≤ (n : ℕ∞) := hn.le
    obtain ⟨other, ho, hu, hw⟩ :=
      (solve_restricted_correct _ edge weight available n).mp hnle
    have hcost := hc.2 other (Finset.mem_powerset.mpr ho) hu
    exact le_antisymm hle (by rw [hn]; exact ENat.natCast_le_natCast.mpr (hcost.trans hw))
  · rintro ⟨hs, hq⟩
    refine ⟨hs, ?_⟩
    intro other ho hu
    have hle : (query available edge weight chosen).1 ≤
        (CanonicalCover.cost weight other : ℕ∞) :=
      (solve_restricted_correct _ edge weight available _).mpr
        ⟨other, Finset.mem_powerset.mp ho, hu, le_rfl⟩
    rw [hq] at hle
    exact ENat.natCast_le_natCast.mp hle

theorem query_work_le (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) :
    (query available edge weight chosen).2 ≤
      2 * 2 ^ (CanonicalCover.covered edge chosen).card + available.card *
        (2 ^ (CanonicalCover.covered edge chosen).card *
          (2 * 2 ^ (CanonicalCover.covered edge chosen).card + 1)) := by
  have h := SmallCoverDP.solve_work_le (CanonicalCover.covered edge chosen) edge weight
    (restricted available edge (CanonicalCover.covered edge chosen)).toList
  simp only [Finset.length_toList] at h
  exact h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)) _)

/-- Width `k` and at most `ell` chosen sets restrict the DP to at most
`k*ell` universe elements; the operation bound is polynomial in `m` and
exponential only in this small union. -/
theorem small_query_work_le (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) (k ell : ℕ)
    (hsize : chosen.card ≤ ell) (hwidth : ∀ e ∈ chosen, (edge e).card ≤ k) :
    (query available edge weight chosen).2 ≤
      2 * 2 ^ (k * ell) + available.card *
        (2 ^ (k * ell) * (2 * 2 ^ (k * ell) + 1)) := by
  apply (query_work_le available edge weight chosen).trans
  have hcard := (CanonicalCover.covered_card_le edge chosen k hwidth).trans
    (Nat.mul_le_mul_left k hsize)
  gcongr

end Sudoku.SmallCoverCanonical
