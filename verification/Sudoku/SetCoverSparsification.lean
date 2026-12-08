import Sudoku.CanonicalCover
import Sudoku.GreedyContainers
import Sudoku.ContainerEntropy

/-!
# Set Cover sparsification by canonical covers and greedy containers

The finite output below is an actual construction. Its preservation theorem
uses the explicitly weighted canonical family, so neither canonicality nor
cover preservation is postulated. The numerical binomial bound is an input
to this generic theorem. This module does not assign unit cost to evaluating
the canonical-family predicate: that computation requires its own algorithm
and runtime analysis.
-/

namespace Sudoku.SetCoverSparsification

open scoped BigOperators

variable {E U : Type*} [LinearOrder E] [DecidableEq U]

/-- Available indices, not the elements of their covered universe, form
the ground set for the greedy container algorithm. -/
noncomputable def containers (available : Finset E) (edge : E → Finset U)
    (ell d : ℕ) : Finset (Finset E) :=
  GreedyContainers.containers available (CanonicalCover.minimumFamily available edge) ell d

def Feasible (available : Finset E) (edge : E → Finset U)
    (target : Finset U) (budget : ℕ) : Prop :=
  ∃ chosen ⊆ available, target ⊆ CanonicalCover.covered edge chosen ∧ chosen.card ≤ budget

/-- The concrete canonical family supplies all hypotheses of the greedy
container lemma; only the stated integer parameter inequality remains. -/
theorem container_bounds (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell) :
    (containers available edge ell d).card < d ^ ell ∧
      (∀ C ∈ containers available edge ell d, C ⊆ available ∧ C.card < 2 * ell * d) ∧
      ∀ S ∈ CanonicalCover.minimumFamily available edge,
        ∃ C ∈ containers available edge ell d, S ⊆ C := by
  apply GreedyContainers.container_lemma available
    (CanonicalCover.minimumFamily available edge) ell d hell hd
  · intro s hs t ht
    exact CanonicalCover.minimumFamily_downwardClosed available edge hs ht
  · intro s hs
    exact CanonicalCover.minimumFamily_subset available edge hs
  · exact (CanonicalCover.minimumFamily_small_card_le_binomial
      available edge ground k ell hin hwidth).trans_lt hbudget

/-- At least one optimum survives: every feasible cover can be replaced by
a no-larger cover inside one of the sparse output families. -/
theorem preserves_cover (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell)
    (chosen : Finset E) (hchosen : chosen ⊆ available) :
    ∃ C ∈ containers available edge ell d,
      ∃ canonical ⊆ C,
        CanonicalCover.covered edge canonical = CanonicalCover.covered edge chosen ∧
          canonical.card ≤ chosen.card := by
  obtain ⟨canonical, hc, hu, hs⟩ :=
    CanonicalCover.minimumFamily_representative available edge chosen hchosen
  obtain ⟨C, hC, hsub⟩ :=
    (container_bounds available edge ground k ell d hell hd hin hwidth hbudget).2.2
      canonical hc
  exact ⟨C, hC, canonical, hsub, hu, hs⟩

/-- Branches are combined by existential disjunction. This is a decision
sparsifier; summing solution counts over its outputs would overcount. -/
theorem decision_preserved (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell)
    (target : Finset U) (budget : ℕ) :
    Feasible available edge target budget ↔
      ∃ C ∈ containers available edge ell d, Feasible C edge target budget := by
  constructor
  · rintro ⟨chosen, hchosen, hcover, hcard⟩
    obtain ⟨C, hC, canonical, hsub, hu, hs⟩ :=
      preserves_cover available edge ground k ell d hell hd hin hwidth hbudget
        chosen hchosen
    refine ⟨C, hC, canonical, hsub, ?_, hs.trans hcard⟩
    rwa [hu]
  · rintro ⟨C, hC, chosen, hchosen, hcover, hcard⟩
    have hsub := (container_bounds available edge ground k ell d hell hd hin hwidth
      hbudget).2.1 C hC
    exact ⟨chosen, hchosen.trans hsub.1, hcover, hcard⟩

/-- The integer degree used for four-element Set Cover eliminates the
abstract small-family inequality from the sparsifier's specification. -/
noncomputable def fourContainers (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (ell : ℕ) : Finset (Finset E) :=
  containers available edge ell (ContainerEntropy.degree ground.card ell)

theorem four_container_bounds (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4) :
    (fourContainers available edge ground ell).card <
        ContainerEntropy.degree ground.card ell ^ ell ∧
      (∀ C ∈ fourContainers available edge ground ell,
        C ⊆ available ∧ C.card < 2 * ell * ContainerEntropy.degree ground.card ell) ∧
      ∀ S ∈ CanonicalCover.minimumFamily available edge,
        ∃ C ∈ fourContainers available edge ground ell, S ⊆ C :=
  container_bounds available edge ground 4 ell (ContainerEntropy.degree ground.card ell)
    hell (ContainerEntropy.degree_pos _ _) hin hwidth
    (ContainerEntropy.four_uniform_budget ground.card ell hell hsize)

theorem four_decision_preserved (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4)
    (target : Finset U) (budget : ℕ) :
    Feasible available edge target budget ↔
      ∃ C ∈ fourContainers available edge ground ell, Feasible C edge target budget :=
  decision_preserved available edge ground 4 ell (ContainerEntropy.degree ground.card ell)
    hell (ContainerEntropy.degree_pos _ _) hin hwidth
    (ContainerEntropy.four_uniform_budget ground.card ell hell hsize) target budget

end Sudoku.SetCoverSparsification
