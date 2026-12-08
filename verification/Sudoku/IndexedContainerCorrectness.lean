import Sudoku.OuterPreprocessingProgram
import Sudoku.ExplicitWeightSparsification

/-!
# Correctness of the containers emitted by the indexed preprocessing program

The physical preprocessing program keeps the global `Fin m` weights through
every retained-mask query. Its small canonical family is identified with the
same globally weighted family in `ExplicitWeightSparsification`; no equality
with the subtype-enumerated `weightOn` construction is used. The finite-size
branch retains the original mask, so cover preservation holds at every size.
-/

namespace Sudoku.IndexedContainerCorrectness

open ComputableContainerSchedule
open scoped BigOperators

variable {m N : ℕ}

/-- Global binary weights separate subsets even when the retained mask
removes some original indices. The entropy bound therefore applies directly
to the small family materialized by the executing preprocessing program. -/
theorem small_family_card_lt (edge : Fin m → Finset (Fin N)) (retained : List Bool)
    (hwidth : ∀ i, (edge i).card ≤ 4)
    (hlarge : 4 * fingerprintLimit N ≤ N) :
    (OuterLargeBranch.smallFamily edge retained).card < degree N ^ fingerprintLimit N := by
  have hsmall := CanonicalCover.small_family_card_le_binomial
    (FinMaskSelection.decode m retained) edge CanonicalWeights.weight
    (ExplicitWeightSparsification.indexed_separates (FinMaskSelection.decode m retained))
    (Finset.univ : Finset (Fin N)) 4 (fingerprintLimit N)
    (fun i _ => Finset.subset_univ (edge i)) (fun i _ => hwidth i)
  have hbound : (OuterLargeBranch.smallFamily edge retained).card ≤
      ∑ j ∈ Finset.range (4 * fingerprintLimit N + 1), N.choose j := by
    simpa only [OuterLargeBranch.smallFamily, OuterLargeBranch.canonicalFamily,
      OuterLargeBranch.ground, GreedyContainers.small, Finset.card_univ,
      Fintype.card_fin] using hsmall
  exact hbound.trans_lt
    (ContainerEntropy.four_uniform_budget N (fingerprintLimit N)
      (fingerprintLimit_pos N) hlarge)

/-- The actual large-branch output agrees with the checked sparsifier using
the same global index weights, including its canonical replacement rule. -/
theorem containers_large_eq_four (edge : Fin m → Finset (Fin N)) (retained : List Bool)
    (hwidth : ∀ i, (edge i).card ≤ 4)
    (hlarge : 4 * fingerprintLimit N ≤ N) :
    OuterPreprocessingProgram.containers edge retained =
      ExplicitWeightSparsification.fourContainers (FinMaskSelection.decode m retained)
        edge CanonicalWeights.weight (Finset.univ : Finset (Fin N)) (fingerprintLimit N) := by
  rw [OuterPreprocessingProgram.containers, if_pos hlarge,
    OuterLargeBranch.containerFamily_eq_full edge retained (fingerprintLimit_pos N)
      (ContainerEntropy.degree_pos N (fingerprintLimit N))
      (small_family_card_lt edge retained hwidth hlarge)]
  symm
  simpa only [ExplicitWeightSparsification.containers, OuterLargeBranch.canonicalFamily,
    OuterLargeBranch.ground, ComputableContainerSchedule.degree, Finset.card_univ,
    Fintype.card_fin] using
    ExplicitWeightSparsification.fourContainers_eq (FinMaskSelection.decode m retained)
      edge CanonicalWeights.weight
      (ExplicitWeightSparsification.indexed_separates (FinMaskSelection.decode m retained))
      (Finset.univ : Finset (Fin N)) (fingerprintLimit N) (fingerprintLimit_pos N)
      (by simpa only [Finset.card_univ, Fintype.card_fin] using hlarge)
      (fun i _ => Finset.subset_univ (edge i)) (fun i _ => hwidth i)

/-- Every emitted large-instance container uses original retained indices
and satisfies the strict size bound needed by the formula backend. -/
theorem large_bounds (edge : Fin m → Finset (Fin N)) (retained : List Bool)
    (hwidth : ∀ i, (edge i).card ≤ 4)
    (hlarge : 4 * fingerprintLimit N ≤ N) :
    (OuterPreprocessingProgram.containers edge retained).card <
        degree N ^ fingerprintLimit N ∧
      (∀ C ∈ OuterPreprocessingProgram.containers edge retained,
        C ⊆ FinMaskSelection.decode m retained ∧ C.card < 2 * fingerprintLimit N * degree N) ∧
      ∀ chosen ∈ CanonicalCover.family (FinMaskSelection.decode m retained)
          edge CanonicalWeights.weight,
        ∃ C ∈ OuterPreprocessingProgram.containers edge retained, chosen ⊆ C := by
  rw [containers_large_eq_four edge retained hwidth hlarge]
  simpa only [ComputableContainerSchedule.degree, Finset.card_univ, Fintype.card_fin] using
    ExplicitWeightSparsification.four_container_bounds (FinMaskSelection.decode m retained)
      edge CanonicalWeights.weight
      (ExplicitWeightSparsification.indexed_separates (FinMaskSelection.decode m retained))
      (Finset.univ : Finset (Fin N)) (fingerprintLimit N) (fingerprintLimit_pos N)
      (by simpa only [Finset.card_univ, Fintype.card_fin] using hlarge)
      (fun i _ => Finset.subset_univ (edge i)) (fun i _ => hwidth i)

/-- The finite-size branch emits exactly the original retained family. -/
theorem containers_fallback (edge : Fin m → Finset (Fin N)) (retained : List Bool)
    (hsmall : ¬ 4 * fingerprintLimit N ≤ N) :
    OuterPreprocessingProgram.containers edge retained = {FinMaskSelection.decode m retained} := by
  simp only [OuterPreprocessingProgram.containers, if_neg hsmall]

/-- Index containment holds for every size and every mask, including masks
whose list length differs from the ambient index count. -/
theorem containers_subset (edge : Fin m → Finset (Fin N)) (retained : List Bool)
    (hwidth : ∀ i, (edge i).card ≤ 4)
    {C : Finset (Fin m)} (hC : C ∈ OuterPreprocessingProgram.containers edge retained) :
    C ⊆ FinMaskSelection.decode m retained := by
  by_cases hlarge : 4 * fingerprintLimit N ≤ N
  · exact ((large_bounds edge retained hwidth hlarge).2.1 C hC).1
  · rw [containers_fallback edge retained hlarge, Finset.mem_singleton] at hC
    subst C
    exact Finset.Subset.refl _

/-- All-size preservation for any requested target and cover budget. The
large branch uses cardinality-preserving canonical representatives under
the global weights; the fallback branch preserves the family exactly. -/
theorem feasible_iff (edge : Fin m → Finset (Fin N)) (retained : List Bool)
    (hwidth : ∀ i, (edge i).card ≤ 4) (target : Finset (Fin N)) (budget : ℕ) :
    SetCoverSparsification.Feasible (FinMaskSelection.decode m retained) edge target budget ↔
      ∃ C ∈ OuterPreprocessingProgram.containers edge retained,
        SetCoverSparsification.Feasible C edge target budget := by
  by_cases hlarge : 4 * fingerprintLimit N ≤ N
  · rw [containers_large_eq_four edge retained hwidth hlarge]
    exact ExplicitWeightSparsification.indexed_four_decision_preserved
      (FinMaskSelection.decode m retained) edge (Finset.univ : Finset (Fin N))
      (fingerprintLimit N) (fingerprintLimit_pos N)
      (by simpa only [Finset.card_univ, Fintype.card_fin] using hlarge)
      (fun i _ => Finset.subset_univ (edge i)) (fun i _ => hwidth i) target budget
  · rw [containers_fallback edge retained hlarge]
    simp only [Finset.mem_singleton, exists_eq_left]

theorem feasible_univ_iff (edge : Fin m → Finset (Fin N))
    (available : Finset (Fin m)) (budget : ℕ) :
    SetCoverSparsification.Feasible available edge Finset.univ budget ↔
      ∃ chosen ⊆ available, chosen.card ≤ budget ∧
        ∀ u : Fin N, ∃ i ∈ chosen, u ∈ edge i := by
  constructor
  · rintro ⟨chosen, hchosen, hcover, hsize⟩
    refine ⟨chosen, hchosen, hsize, ?_⟩
    intro u
    exact Finset.mem_biUnion.mp (hcover (Finset.mem_univ u))
  · rintro ⟨chosen, hchosen, hsize, hcover⟩
    refine ⟨chosen, hchosen, ?_, hsize⟩
    intro u _
    exact Finset.mem_biUnion.mpr (hcover u)

/-- The bounded-cover decision equivalence for the exact containers returned
by the preprocessing machine. No machine execution or oracle is assumed. -/
theorem decision_preserved (edge : Fin m → Finset (Fin N)) (retained : List Bool)
    (hwidth : ∀ i, (edge i).card ≤ 4) (budget : ℕ) :
    (∃ chosen ⊆ FinMaskSelection.decode m retained, chosen.card ≤ budget ∧
      ∀ u : Fin N, ∃ i ∈ chosen, u ∈ edge i) ↔
      ∃ C ∈ OuterPreprocessingProgram.containers edge retained,
        ∃ chosen ⊆ C, chosen.card ≤ budget ∧
          ∀ u : Fin N, ∃ i ∈ chosen, u ∈ edge i := by
  simpa only [feasible_univ_iff] using feasible_iff edge retained hwidth Finset.univ budget

end Sudoku.IndexedContainerCorrectness
