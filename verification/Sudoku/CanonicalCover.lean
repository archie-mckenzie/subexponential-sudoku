import Sudoku.CanonicalWeights
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Canonical covers and their hereditary family

An additive positive objective breaks ties between subfamilies. A cover is
canonical for its union when it minimizes that objective among the available
subfamilies with the same union. Replacing a subfamily in an optimum proves
heredity. Injective subset sums make the union map injective on canonical
covers, which bounds the number of small canonical covers independently of
the number of available sets.
-/

namespace Sudoku.CanonicalCover

open scoped BigOperators

variable {E U : Type*} [DecidableEq E] [DecidableEq U]

def covered (edge : E → Finset U) (chosen : Finset E) : Finset U :=
  chosen.biUnion edge

def cost (weight : E → ℕ) (chosen : Finset E) : ℕ :=
  ∑ e ∈ chosen, weight e

def IsCanonical (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) : Prop :=
  chosen ⊆ available ∧ ∀ other ∈ available.powerset,
    covered edge other = covered edge chosen → cost weight chosen ≤ cost weight other

instance decidableIsCanonical (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) :
    Decidable (IsCanonical available edge weight chosen) := by
  unfold IsCanonical
  infer_instance

/-- This finite family is defined by exhaustive, decidable comparisons. The
definition itself does not claim an efficient enumeration algorithm. -/
def family (available : Finset E) (edge : E → Finset U) (weight : E → ℕ) :
    Finset (Finset E) :=
  available.powerset.filter (IsCanonical available edge weight)

@[simp] theorem mem_family (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) :
    chosen ∈ family available edge weight ↔ IsCanonical available edge weight chosen := by
  simp only [family, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem exists_canonical (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E) (hchosen : chosen ⊆ available) :
    ∃ canonical, IsCanonical available edge weight canonical ∧
      covered edge canonical = covered edge chosen ∧
      cost weight canonical ≤ cost weight chosen := by
  let competitors := available.powerset.filter
    (fun s => covered edge s = covered edge chosen)
  have hmem : chosen ∈ competitors := by simp [competitors, hchosen]
  obtain ⟨canonical, hc, hmin⟩ := competitors.exists_min_image (cost weight) ⟨chosen, hmem⟩
  have hcanonical := Finset.mem_filter.mp hc
  refine ⟨canonical, ⟨Finset.mem_powerset.mp hcanonical.1, ?_⟩,
    hcanonical.2, hmin chosen hmem⟩
  intro other ho heq
  exact hmin other (Finset.mem_filter.mpr ⟨ho, heq.trans hcanonical.2⟩)

theorem covered_mono (edge : E → Finset U) {s t : Finset E} (hst : s ⊆ t) :
    covered edge s ⊆ covered edge t := Finset.biUnion_subset_biUnion_of_subset_left edge hst

theorem covered_union (edge : E → Finset U) (s t : Finset E) :
    covered edge (s ∪ t) = covered edge s ∪ covered edge t :=
  Finset.union_biUnion

theorem cost_union_le (weight : E → ℕ) (s t : Finset E) :
    cost weight (s ∪ t) ≤ cost weight s + cost weight t := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := weight)
  unfold cost
  omega

/-- Every subfamily of a canonical cover is canonical for its own union. -/
theorem hereditary (available : Finset E) (edge : E → Finset U) (weight : E → ℕ)
    {chosen small : Finset E} (hchosen : IsCanonical available edge weight chosen)
    (hsmall : small ⊆ chosen) : IsCanonical available edge weight small := by
  refine ⟨hsmall.trans hchosen.1, ?_⟩
  intro other hother heq
  have hotherSub := Finset.mem_powerset.mp hother
  let replacement := (chosen \ small) ∪ other
  have hsub : replacement ⊆ available :=
    Finset.union_subset (Finset.sdiff_subset.trans hchosen.1) hotherSub
  have hunion : covered edge replacement = covered edge chosen := by
    rw [covered_union, heq, ← covered_union, Finset.sdiff_union_of_subset hsmall]
  have hmin := hchosen.2 replacement (Finset.mem_powerset.mpr hsub) hunion
  have hupper := cost_union_le weight (chosen \ small) other
  have hsplit : cost weight (chosen \ small) + cost weight small = cost weight chosen := by
    exact Finset.sum_sdiff hsmall
  dsimp [replacement] at hmin
  omega

theorem family_downwardClosed (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) {chosen small : Finset E}
    (hchosen : chosen ∈ family available edge weight) (hsmall : small ⊆ chosen) :
    small ∈ family available edge weight :=
  (mem_family _ _ _ _).mpr (hereditary _ _ _ ((mem_family _ _ _ _).mp hchosen) hsmall)

/-- Tie-breaking is stated precisely: the total weights distinguish every
two available subfamilies. The explicit binary construction is separate. -/
def Separates (available : Finset E) (weight : E → ℕ) : Prop :=
  ∀ s ⊆ available, ∀ t ⊆ available, cost weight s = cost weight t → s = t

theorem union_injective (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    {s t : Finset E} (hs : IsCanonical available edge weight s)
    (ht : IsCanonical available edge weight t)
    (heq : covered edge s = covered edge t) : s = t := by
  apply hsep s hs.1 t ht.1
  exact Nat.le_antisymm (hs.2 t (Finset.mem_powerset.mpr ht.1) heq.symm)
    (ht.2 s (Finset.mem_powerset.mpr hs.1) heq)

theorem covered_card_le (edge : E → Finset U) (chosen : Finset E) (k : ℕ)
    (hwidth : ∀ e ∈ chosen, (edge e).card ≤ k) :
    (covered edge chosen).card ≤ k * chosen.card := by
  calc
    _ ≤ ∑ e ∈ chosen, (edge e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ chosen, k := Finset.sum_le_sum hwidth
    _ = _ := by simp [Nat.mul_comm]

/-- A bounded-size canonical cover is uniquely identified by a union of at
most `k*ell` universe elements. This is the entropy input to containers. -/
theorem small_family_card_le (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (ground : Finset U) (k ell : ℕ)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k) :
    ((family available edge weight).filter (fun s => s.card ≤ ell)).card ≤
      (ground.powerset.filter (fun u => u.card ≤ k * ell)).card := by
  let small := (family available edge weight).filter (fun s => s.card ≤ ell)
  have hinj : Set.InjOn (covered edge) (↑small : Set (Finset E)) := by
    intro s hs t ht heq
    exact union_injective available edge weight hsep
      ((mem_family _ _ _ _).mp (Finset.mem_filter.mp hs).1)
      ((mem_family _ _ _ _).mp (Finset.mem_filter.mp ht).1) heq
  calc
    small.card = (small.image (covered edge)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (ground.powerset.filter (fun u => u.card ≤ k * ell)).card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hfamily, hsize⟩ := Finset.mem_filter.mp hs
      have hsSub := ((mem_family _ _ _ _).mp hfamily).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
        exact hin e (hsSub he) hxe
      · exact (covered_card_le edge s k (fun e he => hwidth e (hsSub he))).trans
          (Nat.mul_le_mul_left k hsize)

theorem bounded_powerset_card_le (ground : Finset U) (r : ℕ) :
    (ground.powerset.filter (fun u => u.card ≤ r)).card ≤
      ∑ j ∈ Finset.range (r + 1), ground.card.choose j := by
  calc
    _ ≤ ((Finset.range (r + 1)).biUnion (fun j => ground.powersetCard j)).card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_biUnion.mpr ⟨u.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hsub, rfl⟩⟩
    _ ≤ ∑ j ∈ Finset.range (r + 1), (ground.powersetCard j).card :=
      Finset.card_biUnion_le
    _ = _ := by simp only [Finset.card_powersetCard]

theorem small_family_card_le_binomial (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (ground : Finset U) (k ell : ℕ)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k) :
    ((family available edge weight).filter (fun s => s.card ≤ ell)).card ≤
      ∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j :=
  (small_family_card_le available edge weight hsep ground k ell hin hwidth).trans
    (bounded_powerset_card_le ground (k * ell))

section ExplicitWeights

variable [Fintype E]

/-- The explicit binary weights supply the tie-breaking property. -/
theorem weightFor_separates (available : Finset E) :
    Separates available (CanonicalWeights.weightFor E) := by
  intro s _ t _ heq
  exact CanonicalWeights.weightFor_sum_injective E heq

end ExplicitWeights

/-- Enumerating only available indices keeps the tie-breaking objective's
bit length polynomial in the explicitly listed input family. -/
theorem weightOn_separates (available : Finset E) :
    Separates available (CanonicalWeights.weightOn available) := by
  intro s hs t ht heq
  exact CanonicalWeights.weightOn_separates available s t hs ht heq

/-- This fixed family contains a minimum-cardinality representative of
every realizable union. There is no assumed canonical-cover oracle. -/
noncomputable def minimumFamily (available : Finset E) (edge : E → Finset U) :
    Finset (Finset E) := family available edge (CanonicalWeights.weightOn available)

theorem minimumFamily_subset (available : Finset E) (edge : E → Finset U)
    {s : Finset E} (hs : s ∈ minimumFamily available edge) : s ⊆ available :=
  ((mem_family _ _ _ _).mp hs).1

theorem minimumFamily_downwardClosed (available : Finset E) (edge : E → Finset U)
    {s t : Finset E} (hs : s ∈ minimumFamily available edge) (ht : t ⊆ s) :
    t ∈ minimumFamily available edge := family_downwardClosed _ _ _ hs ht

theorem minimumFamily_representative (available : Finset E) (edge : E → Finset U)
    (chosen : Finset E) (hchosen : chosen ⊆ available) :
    ∃ canonical ∈ minimumFamily available edge,
      covered edge canonical = covered edge chosen ∧ canonical.card ≤ chosen.card := by
  obtain ⟨canonical, hc, hu, hw⟩ := exists_canonical available edge
    (CanonicalWeights.weightOn available) chosen hchosen
  exact ⟨canonical, (mem_family _ _ _ _).mpr hc, hu,
    CanonicalWeights.weightOn_card_le available canonical chosen hc.1 hchosen hw⟩

theorem minimumFamily_small_card_le_binomial (available : Finset E)
    (edge : E → Finset U) (ground : Finset U) (k ell : ℕ)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k) :
    ((minimumFamily available edge).filter (fun s => s.card ≤ ell)).card ≤
      ∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j :=
  small_family_card_le_binomial available edge (CanonicalWeights.weightOn available)
    (weightOn_separates available) ground k ell hin hwidth

end Sudoku.CanonicalCover
