import Sudoku.SmallFamilyEnumeration

/-!
# Sparsification with fixed executable index weights

The objective is an explicit input to this construction. In particular,
`CanonicalWeights.weight : Fin m → ℕ` keeps the same rank for every candidate
through every deletion query; it is never identified with `weightOn`'s
noncomputable enumeration of an available subtype. This module proves the
semantic bridge. Primitive execution costs belong to the program modules.
-/

namespace Sudoku.ExplicitWeightSparsification

open CanonicalCover
open scoped BigOperators

variable {E U : Type*} [LinearOrder E] [DecidableEq U]

/-- The objective first minimizes cardinality on available subfamilies. -/
def PrioritizesCardinality (available : Finset E) (weight : E → ℕ) : Prop :=
  ∀ s ⊆ available, ∀ t ⊆ available,
    cost weight s ≤ cost weight t → s.card ≤ t.card

theorem separates_restrict {available restricted : Finset E} {weight : E → ℕ}
    (hsep : Separates available weight) (hsub : restricted ⊆ available) :
    Separates restricted weight :=
  fun s hs t ht => hsep s (hs.trans hsub) t (ht.trans hsub)

theorem prioritizes_restrict {available restricted : Finset E} {weight : E → ℕ}
    (hcard : PrioritizesCardinality available weight) (hsub : restricted ⊆ available) :
    PrioritizesCardinality restricted weight :=
  fun s hs t ht => hcard s (hs.trans hsub) t (ht.trans hsub)

/-- The conceptual family provides the specification, not its enumeration
algorithm. `enumeratedContainers` below uses the small-target DP instead. -/
def containers (available : Finset E) (edge : E → Finset U) (weight : E → ℕ)
    (ell d : ℕ) : Finset (Finset E) :=
  GreedyContainers.containers available (family available edge weight) ell d

theorem container_bounds (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell) :
    (containers available edge weight ell d).card < d ^ ell ∧
      (∀ C ∈ containers available edge weight ell d,
        C ⊆ available ∧ C.card < 2 * ell * d) ∧
      ∀ S ∈ family available edge weight,
        ∃ C ∈ containers available edge weight ell d, S ⊆ C := by
  apply GreedyContainers.container_lemma available
    (family available edge weight) ell d hell hd
  · intro s hs t ht
    exact family_downwardClosed available edge weight hs ht
  · intro s hs
    exact ((mem_family _ _ _ _).mp hs).1
  · exact (small_family_card_le_binomial available edge weight hsep
      ground k ell hin hwidth).trans_lt hbudget

theorem representative (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hcard : PrioritizesCardinality available weight)
    (chosen : Finset E) (hchosen : chosen ⊆ available) :
    ∃ canonical ∈ family available edge weight,
      covered edge canonical = covered edge chosen ∧ canonical.card ≤ chosen.card := by
  obtain ⟨canonical, hc, hu, hw⟩ := exists_canonical available edge weight chosen hchosen
  exact ⟨canonical, (mem_family _ _ _ _).mpr hc, hu,
    hcard canonical hc.1 chosen hchosen hw⟩

theorem preserves_cover (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (hcard : PrioritizesCardinality available weight)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell)
    (chosen : Finset E) (hchosen : chosen ⊆ available) :
    ∃ C ∈ containers available edge weight ell d,
      ∃ canonical ⊆ C,
        covered edge canonical = covered edge chosen ∧ canonical.card ≤ chosen.card := by
  obtain ⟨canonical, hc, hu, hs⟩ :=
    representative available edge weight hcard chosen hchosen
  obtain ⟨C, hC, hsub⟩ :=
    (container_bounds available edge weight hsep ground k ell d hell hd hin hwidth
      hbudget).2.2 canonical hc
  exact ⟨C, hC, canonical, hsub, hu, hs⟩

theorem decision_preserved (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (hcard : PrioritizesCardinality available weight)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell)
    (target : Finset U) (budget : ℕ) :
    SetCoverSparsification.Feasible available edge target budget ↔
      ∃ C ∈ containers available edge weight ell d,
        SetCoverSparsification.Feasible C edge target budget := by
  constructor
  · rintro ⟨chosen, hchosen, hcover, hsize⟩
    obtain ⟨C, hC, canonical, hsub, hu, hs⟩ :=
      preserves_cover available edge weight hsep hcard ground k ell d hell hd
        hin hwidth hbudget chosen hchosen
    refine ⟨C, hC, canonical, hsub, ?_, hs.trans hsize⟩
    rwa [hu]
  · rintro ⟨C, hC, chosen, hchosen, hcover, hsize⟩
    have hsub := (container_bounds available edge weight hsep ground k ell d hell hd
      hin hwidth hbudget).2.1 C hC
    exact ⟨chosen, hchosen.trans hsub.1, hcover, hsize⟩

/-- Only the DP-generated small canonical family is supplied to the greedy
procedure; its full conceptual family is absent from this definition. -/
noncomputable def enumeratedContainers (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (ground : Finset U) (k ell d : ℕ) : Finset (Finset E) :=
  GreedyContainers.containers available
    (SmallFamilyEnumeration.enumerate available edge weight ground k ell).1.toFinset ell d

theorem enumeratedContainers_eq (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell) :
    enumeratedContainers available edge weight ground k ell d =
      containers available edge weight ell d := by
  unfold enumeratedContainers containers
  rw [SmallFamilyEnumeration.enumerate_correct available edge weight hsep ground k ell
    hin hwidth]
  apply GreedyContainers.containers_small_family available
    (family available edge weight) ell d hell hd
  · intro s hs t ht
    exact family_downwardClosed available edge weight hs ht
  · exact (small_family_card_le_binomial available edge weight hsep ground k ell hin
      hwidth).trans_lt hbudget

noncomputable def fourContainers (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (ground : Finset U) (ell : ℕ) : Finset (Finset E) :=
  enumeratedContainers available edge weight ground 4 ell
    (ContainerEntropy.degree ground.card ell)

theorem fourContainers_eq (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (ground : Finset U) (ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4) :
    fourContainers available edge weight ground ell =
      containers available edge weight ell (ContainerEntropy.degree ground.card ell) :=
  enumeratedContainers_eq available edge weight hsep ground 4 ell
    (ContainerEntropy.degree ground.card ell) hell (ContainerEntropy.degree_pos _ _) hin
    hwidth (ContainerEntropy.four_uniform_budget ground.card ell hell hsize)

theorem four_container_bounds (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (ground : Finset U) (ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4) :
    (fourContainers available edge weight ground ell).card <
        ContainerEntropy.degree ground.card ell ^ ell ∧
      (∀ C ∈ fourContainers available edge weight ground ell,
        C ⊆ available ∧ C.card < 2 * ell * ContainerEntropy.degree ground.card ell) ∧
      ∀ S ∈ family available edge weight,
        ∃ C ∈ fourContainers available edge weight ground ell, S ⊆ C := by
  rw [fourContainers_eq available edge weight hsep ground ell hell hsize hin hwidth]
  exact container_bounds available edge weight hsep ground 4 ell
    (ContainerEntropy.degree ground.card ell) hell (ContainerEntropy.degree_pos _ _) hin
    hwidth (ContainerEntropy.four_uniform_budget ground.card ell hell hsize)

theorem four_decision_preserved (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (hcard : PrioritizesCardinality available weight)
    (ground : Finset U) (ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4)
    (target : Finset U) (budget : ℕ) :
    SetCoverSparsification.Feasible available edge target budget ↔
      ∃ C ∈ fourContainers available edge weight ground ell,
        SetCoverSparsification.Feasible C edge target budget := by
  rw [fourContainers_eq available edge weight hsep ground ell hell hsize hin hwidth]
  exact decision_preserved available edge weight hsep hcard ground 4 ell
    (ContainerEntropy.degree ground.card ell) hell (ContainerEntropy.degree_pos _ _) hin
    hwidth (ContainerEntropy.four_uniform_budget ground.card ell hell hsize) target budget

section FixedIndices

variable {m : ℕ}

/-- These properties hold for every restricted available family while the
ambient index type and every candidate's binary objective stay fixed. -/
theorem indexed_separates (available : Finset (Fin m)) :
    Separates available CanonicalWeights.weight := by
  intro s _ t _ h
  exact CanonicalWeights.total_injective h

theorem indexed_prioritizes (available : Finset (Fin m)) :
    PrioritizesCardinality available CanonicalWeights.weight := by
  intro s _ t _ h
  exact CanonicalWeights.card_le_of_total_le h

theorem indexed_four_decision_preserved (available : Finset (Fin m))
    (edge : Fin m → Finset U) (ground : Finset U) (ell : ℕ)
    (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4)
    (target : Finset U) (budget : ℕ) :
    SetCoverSparsification.Feasible available edge target budget ↔
      ∃ C ∈ fourContainers available edge CanonicalWeights.weight ground ell,
        SetCoverSparsification.Feasible C edge target budget :=
  four_decision_preserved available edge CanonicalWeights.weight
    (indexed_separates available) (indexed_prioritizes available) ground ell hell hsize
    hin hwidth target budget

end FixedIndices

end Sudoku.ExplicitWeightSparsification
