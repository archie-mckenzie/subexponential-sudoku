import Sudoku.SmallCoverCanonical
import Sudoku.CostedCoverSearch
import Sudoku.CanonicalEnumeration
import Sudoku.SetCoverSparsification

/-!
# Recovering small canonical covers with the subset-table DP

Each target union is solved by the materialized small-universe dynamic
program. Deletion queries recover its unique optimum. In particular this
procedure does not enumerate subfamilies of the original available family.
The charges below count the DP's explicitly counted abstract operations and
the deletion allowances; they are not primitive-machine bit runtimes.
-/

namespace Sudoku.SmallFamilyEnumeration

open CanonicalCover

variable {E U : Type*} [DecidableEq E] [DecidableEq U]

noncomputable def minimum (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) : ℕ∞ × ℕ :=
  SmallCoverDP.solve target edge weight
    (SmallCoverCanonical.restricted available edge target).toList

theorem minimum_correct (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) (budget : ℕ) :
    (minimum target edge weight available).1 ≤ (budget : ℕ∞) ↔
      ∃ chosen ⊆ available, covered edge chosen = target ∧ cost weight chosen ≤ budget :=
  SmallCoverCanonical.solve_restricted_correct target edge weight available budget

noncomputable def test (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (budget : ℕ) (available : Finset E) : Bool × ℕ :=
  let answer := minimum target edge weight available
  (decide (answer.1 ≤ (budget : ℕ∞)), answer.2 + 1)

theorem test_correct (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (budget : ℕ) (available : Finset E) :
    (test target edge weight budget available).1 = true ↔
      ∃ chosen ⊆ available, covered edge chosen = target ∧ cost weight chosen ≤ budget := by
  simpa only [test, decide_eq_true_eq] using minimum_correct target edge weight available budget

theorem test_monotone (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (budget : ℕ) :
    CoverSearch.OracleMonotone (fun available =>
      (test target edge weight budget available).1) := by
  intro s t hst hs
  obtain ⟨chosen, hc, hu, hw⟩ := (test_correct target edge weight budget s).mp hs
  exact (test_correct target edge weight budget t).mpr ⟨chosen, hc.trans hst, hu, hw⟩

/-- Deletion recovers the particular canonical optimum, rather than merely
an arbitrary feasible subfamily. Injective weights resolve all ties. -/
theorem run_recovers (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight) (chosen : Finset E)
    (hc : IsCanonical available edge weight chosen) :
    (CostedCoverSearch.run (test (covered edge chosen) edge weight (cost weight chosen))
      available.toList available).1 = chosen := by
  rw [CostedCoverSearch.result_eq]
  let oracle := fun s => (test (covered edge chosen) edge weight (cost weight chosen) s).1
  let result := (CoverSearch.run oracle available.toList available).1
  have hinitial : oracle available = true :=
    (test_correct _ _ _ _ _).mpr ⟨chosen, hc.1, rfl, le_rfl⟩
  have hresult := CoverSearch.feasible_result oracle available.toList available hinitial
  obtain ⟨other, ho, hu, hw⟩ := (test_correct _ _ _ _ result).mp hresult
  have hresultSub := CoverSearch.result_subset oracle available.toList available
  have hosub : other ⊆ available := ho.trans hresultSub
  have hmin := hc.2 other (Finset.mem_powerset.mpr hosub) hu
  have heq : other = chosen := hsep other hosub chosen hc.1 (Nat.le_antisymm hw hmin)
  have hchosen : oracle chosen = true :=
    (test_correct _ _ _ _ _).mpr ⟨chosen, Finset.Subset.refl _, rfl, le_rfl⟩
  have hminimal := CoverSearch.minimal_result oracle
    (test_monotone _ _ _ _) available.toList available
    (fun e he => Finset.mem_toList.mpr he) chosen (by simpa only [heq] using ho) hchosen
  exact hminimal.symm

/-- Compute the optimum, reject an infeasible target, and otherwise recover
its unique optimum by one deletion query per available set. -/
noncomputable def recover (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) : Option (Finset E) × ℕ :=
  let optimum := minimum target edge weight available
  if optimum.1 = ⊤ then (none, optimum.2 + 1)
  else
    let result := CostedCoverSearch.run (test target edge weight optimum.1.toNat)
      available.toList available
    (some result.1, optimum.2 + 1 + result.2)

theorem minimum_eq_of_canonical (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (chosen : Finset E)
    (hc : IsCanonical available edge weight chosen) :
    (minimum (covered edge chosen) edge weight available).1 = (cost weight chosen : ℕ∞) :=
  ((SmallCoverCanonical.canonical_iff_query available edge weight chosen).mp hc).2

theorem recover_canonical (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight) (chosen : Finset E)
    (hc : IsCanonical available edge weight chosen) :
    (recover (covered edge chosen) edge weight available).1 = some chosen := by
  have hv := minimum_eq_of_canonical available edge weight chosen hc
  simp only [recover, hv, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
  rw [run_recovers available edge weight hsep chosen hc]

theorem minimum_has_canonical (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E)
    (hfinite : (minimum target edge weight available).1 ≠ ⊤) :
    ∃ chosen, IsCanonical available edge weight chosen ∧ covered edge chosen = target := by
  let budget := (minimum target edge weight available).1.toNat
  have hv : (minimum target edge weight available).1 = (budget : ℕ∞) :=
    (ENat.natCast_toNat hfinite).symm
  obtain ⟨chosen, hs, hu, hw⟩ := (minimum_correct target edge weight available budget).mp hv.le
  refine ⟨chosen, ⟨hs, ?_⟩, hu⟩
  intro other ho heq
  have hother : (minimum target edge weight available).1 ≤ (cost weight other : ℕ∞) :=
    (minimum_correct target edge weight available _).mpr
      ⟨other, Finset.mem_powerset.mp ho, heq.trans hu, le_rfl⟩
  rw [hv] at hother
  exact hw.trans (ENat.natCast_le_natCast.mp hother)

/-- Every successful reconstruction is canonical for exactly the requested
union. Infeasible targets are handled by `none`. -/
theorem recover_sound (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) (hsep : Separates available weight)
    (chosen : Finset E) (h : (recover target edge weight available).1 = some chosen) :
    IsCanonical available edge weight chosen ∧ covered edge chosen = target := by
  have hf : (minimum target edge weight available).1 ≠ ⊤ := by
    intro htop
    simp [recover, htop] at h
  obtain ⟨canonical, hc, hu⟩ := minimum_has_canonical target edge weight available hf
  have hr := recover_canonical available edge weight hsep canonical hc
  rw [hu, h] at hr
  have heq : chosen = canonical := Option.some.inj hr
  simpa only [heq] using And.intro hc hu

/-- One full DP call has this checked abstract-operation allowance. -/
def dpAllowance (r m : ℕ) : ℕ :=
  2 * 2 ^ r + m * (2 ^ r * (2 * 2 ^ r + 1))

theorem minimum_work_le (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) :
    (minimum target edge weight available).2 ≤ dpAllowance target.card available.card := by
  have h := SmallCoverDP.solve_work_le target edge weight
    (SmallCoverCanonical.restricted available edge target).toList
  simp only [Finset.length_toList] at h
  exact h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)) _)

/-- The reconstruction uses only polynomially many small-universe DP
operations: the bound is `O(m^2 * 4^r + m^2)` in this abstract model. -/
theorem recover_work_le (target : Finset U) (edge : E → Finset U)
    (weight : E → ℕ) (available : Finset E) :
    (recover target edge weight available).2 ≤
      (available.card + 1) * (dpAllowance target.card available.card + available.card + 2) := by
  have hbase := minimum_work_le target edge weight available
  have hquery (s : Finset E) (hs : s ⊆ available) :
      (test target edge weight (minimum target edge weight available).1.toNat s).2 ≤
        dpAllowance target.card available.card + 1 := by
    have hm := minimum_work_le target edge weight s
    have hc := Finset.card_le_card hs
    have hd : dpAllowance target.card s.card ≤ dpAllowance target.card available.card :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
    exact Nat.add_le_add_right (hm.trans hd) 1
  have hr := CostedCoverSearch.charged_cost_le
    (test target edge weight (minimum target edge weight available).1.toNat)
    available (dpAllowance target.card available.card + 1) hquery
    available.toList available (Finset.Subset.refl _)
  simp only [Finset.length_toList] at hr
  have hallow : dpAllowance target.card available.card + 1 + available.card + 1 =
      dpAllowance target.card available.card + available.card + 2 := by omega
  rw [hallow] at hr
  dsimp only [recover]
  split
  · simp only
    have hpos : dpAllowance target.card available.card + available.card + 2 ≤
        (available.card + 1) * (dpAllowance target.card available.card + available.card + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · simp only
    calc
      _ ≤ dpAllowance target.card available.card + available.card + 2 +
          available.card * (dpAllowance target.card available.card + available.card + 2) := by
        omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Recover one optimum for each directly enumerated small union, and keep
only covers with at most `ell` members. -/
noncomputable def enumerate (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (ground : Finset U) (k ell : ℕ) : List (Finset E) × ℕ :=
  CanonicalEnumeration.run (fun target => recover target edge weight available) ell
    (CanonicalEnumeration.targets ground k ell).toList

/-- The DP/deletion procedure computes exactly the canonical family needed
by the container proof. No canonical-membership oracle is assumed. -/
theorem enumerate_correct (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (hsep : Separates available weight)
    (ground : Finset U) (k ell : ℕ)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k) :
    (enumerate available edge weight ground k ell).1.toFinset =
      (family available edge weight).filter (fun chosen => chosen.card ≤ ell) := by
  rw [enumerate, CanonicalEnumeration.run_targets_output]
  exact CanonicalEnumeration.enumerate_eq_small_family available edge weight
    (fun target => (recover target edge weight available).1)
    (fun target chosen h => recover_sound target edge weight available hsep chosen h)
    (fun chosen hc => recover_canonical available edge weight hsep chosen hc)
    ground k ell hin hwidth

/-- Number of operations in the actual recovery fold. The subset generator,
weight generation and bit costs remain separate from this abstract count. -/
theorem enumerate_work_le (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (ground : Finset U) (k ell : ℕ) :
    (enumerate available edge weight ground k ell).2 ≤
      (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) *
        ((available.card + 1) * (dpAllowance (k * ell) available.card + available.card + 2) + 1) := by
  have hcost (target : Finset U) (ht : target ∈ CanonicalEnumeration.targets ground k ell) :
      (recover target edge weight available).2 ≤
        (available.card + 1) * (dpAllowance (k * ell) available.card + available.card + 2) := by
    have hsize := ((CanonicalEnumeration.mem_targets ground k ell target).mp ht).2
    have hdp : dpAllowance target.card available.card ≤ dpAllowance (k * ell) available.card := by
      unfold dpAllowance
      gcongr
    exact (recover_work_le target edge weight available).trans
      (Nat.mul_le_mul_left _ (by omega))
  have hr := CanonicalEnumeration.run_targets_work_le
    (fun target => recover target edge weight available) ground k ell
    ((available.card + 1) * (dpAllowance (k * ell) available.card + available.card + 2)) hcost
  exact hr.trans (Nat.mul_le_mul_right _
    (CanonicalEnumeration.targets_card_le_binomial ground k ell))

/-- Instantiate the tie-break with the explicit weights on the available
indices, whose bit lengths depend on `available.card`. -/
noncomputable def enumerateMinimum (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell : ℕ) : List (Finset E) × ℕ :=
  enumerate available edge (CanonicalWeights.weightOn available) ground k ell

theorem enumerateMinimum_correct (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell : ℕ)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k) :
    (enumerateMinimum available edge ground k ell).1.toFinset =
      (minimumFamily available edge).filter (fun chosen => chosen.card ≤ ell) :=
  enumerate_correct available edge (CanonicalWeights.weightOn available)
    (weightOn_separates available) ground k ell hin hwidth

theorem enumerateMinimum_work_le (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell : ℕ) :
    (enumerateMinimum available edge ground k ell).2 ≤
      (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) *
        ((available.card + 1) * (dpAllowance (k * ell) available.card + available.card + 2) + 1) :=
  enumerate_work_le available edge (CanonicalWeights.weightOn available) ground k ell

end Sudoku.SmallFamilyEnumeration

namespace Sudoku.SmallFamilyEnumeration

open CanonicalCover

variable {E U : Type*} [LinearOrder E] [DecidableEq U]

/-- The container backend uses the DP-enumerated small canonical family.
The full canonical-family powerset is absent from this construction. -/
noncomputable def enumeratedContainers (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell d : ℕ) : Finset (Finset E) :=
  GreedyContainers.containers available
    (enumerateMinimum available edge ground k ell).1.toFinset ell d

/-- Replacing the conceptual full canonical family by the materialized
DP enumeration preserves every output container. -/
theorem enumeratedContainers_eq (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (k ell d : ℕ) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell) :
    enumeratedContainers available edge ground k ell d =
      SetCoverSparsification.containers available edge ell d := by
  unfold enumeratedContainers SetCoverSparsification.containers
  rw [enumerateMinimum_correct available edge ground k ell hin hwidth]
  apply GreedyContainers.containers_small_family available (minimumFamily available edge)
    ell d hell hd
  · intro s hs t ht
    exact minimumFamily_downwardClosed available edge hs ht
  · exact (minimumFamily_small_card_le_binomial available edge ground k ell hin hwidth).trans_lt
      hbudget

/-- Fully instantiated four-set container construction, including the
integer degree and the DP enumeration of its canonical fingerprints. -/
noncomputable def fourContainers (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (ell : ℕ) : Finset (Finset E) :=
  enumeratedContainers available edge ground 4 ell (ContainerEntropy.degree ground.card ell)

theorem fourContainers_eq (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4) :
    fourContainers available edge ground ell =
      SetCoverSparsification.fourContainers available edge ground ell :=
  enumeratedContainers_eq available edge ground 4 ell
    (ContainerEntropy.degree ground.card ell) hell (ContainerEntropy.degree_pos _ _) hin hwidth
    (ContainerEntropy.four_uniform_budget ground.card ell hell hsize)

/-- The actual DP-based container construction preserves bounded covers.
This is decision preservation, not a disjoint decomposition for counting. -/
theorem four_decision_preserved (available : Finset E) (edge : E → Finset U)
    (ground : Finset U) (ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ ground.card)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ 4)
    (target : Finset U) (budget : ℕ) :
    SetCoverSparsification.Feasible available edge target budget ↔
      ∃ C ∈ fourContainers available edge ground ell,
        SetCoverSparsification.Feasible C edge target budget := by
  rw [fourContainers_eq available edge ground ell hell hsize hin hwidth]
  exact SetCoverSparsification.four_decision_preserved available edge ground ell hell hsize
    hin hwidth target budget

end Sudoku.SmallFamilyEnumeration
