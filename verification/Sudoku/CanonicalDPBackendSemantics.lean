import Sudoku.CanonicalDPRecoverySource
import Sudoku.SmallCoverDPFamilySemantics
import Sudoku.SmallCoverCanonical

/-!
# Exact-union semantics of the executing canonical-cover backend

The concrete family loop retains the original candidate order and filters
each selected edge against the requested target. Consequently its cover
test has an exact-union interpretation. The results below transfer the
list recurrence to finite subfamilies without changing candidate identities
or their weights. Every comparison is numerical, so binary padding is
irrelevant.
-/

namespace Sudoku.CanonicalDPBackendSemantics

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilySemantics

variable {E : Type*} [DecidableEq E] {N : ℕ}

/-- A finite subfamily can be read in any supplied list order. -/
theorem exists_sublist_toFinset (available : List E) (chosen : Finset E)
    (hsub : chosen ⊆ available.toFinset) :
    ∃ xs : List E, xs.Sublist available ∧ xs.toFinset = chosen := by
  let xs := available.filter (fun e => e ∈ chosen)
  refine ⟨xs, List.filter_sublist, ?_⟩
  ext e
  simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩⟩

/-- Every subfamily surviving the target filter has union inside the target. -/
theorem covered_selected_subset (target : Finset (Fin N))
    (edge : E → Finset (Fin N)) (family : List E) (bits : List Bool)
    (chosen : Finset E)
    (hsub : chosen ⊆ (selected target edge family bits).toFinset) :
    CanonicalCover.covered edge chosen ⊆ target := by
  intro u hu
  obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu
  exact selected_mem_subset target edge family bits e
    (List.mem_toFinset.mp (hsub he)) hue

/-- The natural-number value of the word returned by the actual keyed DP. -/
abbrev value (sentinel : List Bool) (states : List (Finset (Fin N)))
    (target : Finset (Fin N)) (edge : E → Finset (Fin N))
    (words : E → List Bool) (family : List E) (bits : List Bool) : ℕ :=
  BinaryArithmetic.toNat (CanonicalDPRecoverySource.optimumWord sentinel
    (masks states) (mask target) (records edge words family) bits)

/-- The numerical DP answer below the sentinel is equivalent to an exact
union cover among the selected eligible candidates. -/
theorem optimum_le_iff (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (budget : ℕ)
    (hbudget : budget < BinaryArithmetic.toNat sentinel) :
    value sentinel states target edge words family bits ≤ budget ↔
      ∃ chosen ⊆ (selected target edge family bits).toFinset,
        CanonicalCover.covered edge chosen = target ∧
        CanonicalCover.cost weight chosen ≤ budget := by
  have hc := final_correct sentinel edge words weight hweight states target
    family bits hclosed htarget budget hbudget
  change value sentinel states target edge words family bits ≤ budget ↔ _ at hc
  rw [hc]
  have hsel : (selected target edge family bits).Nodup :=
    hnodup.sublist (selected_sublist target edge family bits)
  have hrev : (selected target edge family bits).reverse.Nodup :=
    List.nodup_reverse.mpr hsel
  constructor
  · rintro ⟨xs, hxs, hcover, hcost⟩
    have hsub : xs.toFinset ⊆ (selected target edge family bits).toFinset := by
      intro e he
      exact List.mem_toFinset.mpr
        (List.mem_reverse.mp (hxs.subset (List.mem_toFinset.mp he)))
    refine ⟨xs.toFinset, hsub, ?_, ?_⟩
    · exact Finset.Subset.antisymm
        (covered_selected_subset target edge family bits xs.toFinset hsub)
        (by simpa only [SmallCoverCanonical.covered_toFinset] using hcover)
    · simpa only [SmallCoverCanonical.cost_toFinset weight xs (hrev.sublist hxs)]
        using hcost
  · rintro ⟨chosen, hchosen, hcover, hcost⟩
    have hchosen' : chosen ⊆ (selected target edge family bits).reverse.toFinset := by
      simpa using hchosen
    obtain ⟨xs, hxs, heq⟩ := exists_sublist_toFinset
      (selected target edge family bits).reverse chosen hchosen'
    refine ⟨xs, hxs, ?_, ?_⟩
    · simpa only [SmallCoverCanonical.covered_toFinset, heq] using hcover.ge
    · simpa only [SmallCoverCanonical.cost_toFinset weight xs (hrev.sublist hxs), heq]
        using hcost

/-- The Boolean returned by the fixed query program has the same exact-union
meaning. The budget may contain arbitrarily many high zero bits. -/
theorem backend_correct (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits budget : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states)
    (hbudget : BinaryArithmetic.toNat budget < BinaryArithmetic.toNat sentinel) :
    CanonicalDPRecoverySource.backend sentinel (masks states) (mask target)
      (records edge words family) budget bits = true ↔
      ∃ chosen ⊆ (selected target edge family bits).toFinset,
        CanonicalCover.covered edge chosen = target ∧
        CanonicalCover.cost weight chosen ≤ BinaryArithmetic.toNat budget := by
  simpa only [CanonicalDPRecoverySource.backend, SmallCoverDPQueryReadout.answer,
    decide_eq_true_eq] using optimum_le_iff sentinel edge words weight hweight
      states target family bits hnodup hclosed htarget
      (BinaryArithmetic.toNat budget) hbudget

/-- A finite optimum is no larger than any exact-union cover. Covers whose
cost reaches the sentinel require no additional DP query. -/
theorem optimum_le_cost (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states)
    (hfinite : value sentinel states target edge words family bits <
      BinaryArithmetic.toNat sentinel)
    (chosen : Finset E)
    (hchosen : chosen ⊆ (selected target edge family bits).toFinset)
    (hcover : CanonicalCover.covered edge chosen = target) :
    value sentinel states target edge words family bits ≤ CanonicalCover.cost weight chosen := by
  by_cases hc : CanonicalCover.cost weight chosen < BinaryArithmetic.toNat sentinel
  · exact (optimum_le_iff sentinel edge words weight hweight states target family bits
      hnodup hclosed htarget (CanonicalCover.cost weight chosen) hc).mpr
        ⟨chosen, hchosen, hcover, le_rfl⟩
  · exact (Nat.le_of_lt hfinite).trans (Nat.le_of_not_gt hc)

/-- Every optimum below the sentinel is attained, with equality of the
decoded objective and the finite-set cost. -/
theorem optimum_attained (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states)
    (hfinite : value sentinel states target edge words family bits <
      BinaryArithmetic.toNat sentinel) :
    ∃ chosen ⊆ (selected target edge family bits).toFinset,
      CanonicalCover.covered edge chosen = target ∧
      CanonicalCover.cost weight chosen = value sentinel states target edge words family bits := by
  obtain ⟨chosen, hchosen, hcover, hcost⟩ :=
    (optimum_le_iff sentinel edge words weight hweight states target family bits
      hnodup hclosed htarget (value sentinel states target edge words family bits)
      hfinite).mp le_rfl
  exact ⟨chosen, hchosen, hcover, Nat.le_antisymm hcost
    (optimum_le_cost sentinel edge words weight hweight states target family bits
      hnodup hclosed htarget hfinite chosen hchosen hcover)⟩

/-- The target filter can be removed from the witness domain: an exact-union
cover already satisfies that filter. -/
theorem selected_cover_iff_available (target : Finset (Fin N))
    (edge : E → Finset (Fin N)) (weight : E → ℕ)
    (family : List E) (bits : List Bool) (available : Finset E)
    (hselected : (selected target edge family bits).toFinset =
      SmallCoverCanonical.restricted available edge target) (budget : ℕ) :
    (∃ chosen ⊆ (selected target edge family bits).toFinset,
      CanonicalCover.covered edge chosen = target ∧ CanonicalCover.cost weight chosen ≤ budget) ↔
    ∃ chosen ⊆ available,
      CanonicalCover.covered edge chosen = target ∧ CanonicalCover.cost weight chosen ≤ budget := by
  rw [hselected]
  constructor
  · rintro ⟨chosen, hchosen, hcover, hcost⟩
    exact ⟨chosen, hchosen.trans (Finset.filter_subset _ _), hcover, hcost⟩
  · rintro ⟨chosen, hchosen, hcover, hcost⟩
    exact ⟨chosen, SmallCoverCanonical.subset_restricted_of_covered_eq
      available chosen edge target hchosen hcover, hcover, hcost⟩

theorem optimum_le_iff_available (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (available : Finset E)
    (hselected : (selected target edge family bits).toFinset =
      SmallCoverCanonical.restricted available edge target)
    (budget : ℕ) (hbudget : budget < BinaryArithmetic.toNat sentinel) :
    value sentinel states target edge words family bits ≤ budget ↔
      ∃ chosen ⊆ available, CanonicalCover.covered edge chosen = target ∧
        CanonicalCover.cost weight chosen ≤ budget :=
  (optimum_le_iff sentinel edge words weight hweight states target family bits
    hnodup hclosed htarget budget hbudget).trans
      (selected_cover_iff_available target edge weight family bits available hselected budget)

theorem backend_correct_available (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits budget : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (available : Finset E)
    (hselected : (selected target edge family bits).toFinset =
      SmallCoverCanonical.restricted available edge target)
    (hbudget : BinaryArithmetic.toNat budget < BinaryArithmetic.toNat sentinel) :
    CanonicalDPRecoverySource.backend sentinel (masks states) (mask target)
      (records edge words family) budget bits = true ↔
      ∃ chosen ⊆ available, CanonicalCover.covered edge chosen = target ∧
        CanonicalCover.cost weight chosen ≤ BinaryArithmetic.toNat budget :=
  (backend_correct sentinel edge words weight hweight states target family bits budget
    hnodup hclosed htarget hbudget).trans
      (selected_cover_iff_available target edge weight family bits available hselected
        (BinaryArithmetic.toNat budget))

/-- Any available cover whose cost is below the sentinel bounds the concrete
optimum. This form also establishes finiteness from a supplied witness. -/
theorem optimum_minimal_available (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (available : Finset E)
    (hselected : (selected target edge family bits).toFinset =
      SmallCoverCanonical.restricted available edge target)
    (chosen : Finset E) (hchosen : chosen ⊆ available)
    (hcover : CanonicalCover.covered edge chosen = target)
    (hcost : CanonicalCover.cost weight chosen < BinaryArithmetic.toNat sentinel) :
    value sentinel states target edge words family bits ≤ CanonicalCover.cost weight chosen :=
  (optimum_le_iff_available sentinel edge words weight hweight states target family bits
    hnodup hclosed htarget available hselected (CanonicalCover.cost weight chosen) hcost).mpr
      ⟨chosen, hchosen, hcover, le_rfl⟩

/-- If the concrete optimum is finite, every available exact-union cover
has cost at least that optimum. -/
theorem optimum_le_cost_available (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (available : Finset E)
    (hselected : (selected target edge family bits).toFinset =
      SmallCoverCanonical.restricted available edge target)
    (hfinite : value sentinel states target edge words family bits <
      BinaryArithmetic.toNat sentinel)
    (chosen : Finset E) (hchosen : chosen ⊆ available)
    (hcover : CanonicalCover.covered edge chosen = target) :
    value sentinel states target edge words family bits ≤ CanonicalCover.cost weight chosen := by
  apply optimum_le_cost sentinel edge words weight hweight states target family bits
    hnodup hclosed htarget hfinite chosen
  · rw [hselected]
    exact SmallCoverCanonical.subset_restricted_of_covered_eq
      available chosen edge target hchosen hcover
  · exact hcover

/-- Exact-union covers at the concrete optimum are canonical among the
original available candidates, without reindexing them. -/
theorem canonical_of_optimum (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (bits : List Bool) (hnodup : family.Nodup)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (available : Finset E)
    (hselected : (selected target edge family bits).toFinset =
      SmallCoverCanonical.restricted available edge target)
    (hfinite : value sentinel states target edge words family bits <
      BinaryArithmetic.toNat sentinel)
    (chosen : Finset E) (hchosen : chosen ⊆ available)
    (hcover : CanonicalCover.covered edge chosen = target)
    (hcost : CanonicalCover.cost weight chosen =
      value sentinel states target edge words family bits) :
    CanonicalCover.IsCanonical available edge weight chosen := by
  refine ⟨hchosen, ?_⟩
  intro other hother hcoverOther
  rw [hcost]
  exact optimum_le_cost_available sentinel edge words weight hweight states target
    family bits hnodup hclosed htarget available hselected hfinite other
    (Finset.mem_powerset.mp hother) (hcoverOther.trans hcover)

end Sudoku.CanonicalDPBackendSemantics
