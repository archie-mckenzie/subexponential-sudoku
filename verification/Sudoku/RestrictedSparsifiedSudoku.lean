import Sudoku.SparsifiedSudoku

/-!
# Sparsification uniformly over every retained Sudoku family

Deletion search asks about arbitrary subfamilies of the compatible placement
sets. Such subfamilies need not be encodings of new clue boards. This module
constructs and verifies the same sparsifier on each retained family while
keeping the original requirement universe fixed. The selected integer
schedule uses only natural-number arithmetic.
-/

namespace Sudoku.RestrictedSparsifiedSudoku

open SetCoverReduction
open OAI.Algorithms.SubexponentialSAT
open Filter
open scoped Topology

noncomputable section

variable {b : ℕ}

private noncomputable abbrev familyOrder (b : ℕ) : LinearOrder (Finset (Requirement b)) :=
  let e := Fintype.equivFin (Requirement b)
  LinearOrder.lift' (fun s : Finset (Requirement b) => toColex (s.image e))
    (fun _ _ h => Finset.image_injective e.injective (toColex.injective h))

local instance : LinearOrder (Finset (Requirement b)) := familyOrder b

abbrev Family (b : ℕ) := Finset (Finset (Requirement b))
abbrev Formula := SparsifiedSudoku.Formula

def Feasible (available : Family b) : Prop :=
  ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧
    ∀ u : Requirement b, ∃ s ∈ chosen, u ∈ s

def containers (available : Family b) (ell : ℕ) : Finset (Family b) :=
  SmallFamilyEnumeration.fourContainers available id Finset.univ ell

def degree (b ell : ℕ) : ℕ := ContainerEntropy.degree (4 * b ^ 4) ell

theorem containers_eq (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    containers available ell = SetCoverSparsification.fourContainers
      available id (Finset.univ : Finset (Requirement b)) ell := by
  apply SmallFamilyEnumeration.fourContainers_eq _ _ _ _ hell
  · simpa only [Finset.card_univ, card_requirement] using Nat.mul_le_mul_left 4 hsize
  · exact fun _ _ => Finset.subset_univ _
  · exact fun s hs => (setFamily_set_card board s (havailable hs)).le

theorem container_bounds (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    (containers available ell).card < degree b ell ^ ell ∧
      ∀ C ∈ containers available ell,
        C ⊆ available ∧ C.card < 2 * ell * degree b ell := by
  have hsize' : 4 * ell ≤ (Finset.univ : Finset (Requirement b)).card := by
    simpa only [Finset.card_univ, card_requirement] using Nat.mul_le_mul_left 4 hsize
  have h := SetCoverSparsification.four_container_bounds available id
    (Finset.univ : Finset (Requirement b)) ell hell hsize'
    (fun _ _ => Finset.subset_univ _)
    (fun s hs => (setFamily_set_card board s (havailable hs)).le)
  simpa only [containers_eq board available havailable ell hell hsize, degree,
    Finset.card_univ, card_requirement] using And.intro h.1 h.2.1

theorem feasible_iff (available : Family b) :
    SetCoverSparsification.Feasible available id Finset.univ (b ^ 4) ↔
      Feasible available := SparsifiedSudoku.feasible_iff available

theorem feasible_iff_some_formula (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    Feasible available ↔ ∃ C ∈ containers available ell,
      SAT.Satisfiable (SparseCoverApplication.formulaFin C) := by
  rw [← feasible_iff]
  have hsize' : 4 * ell ≤ (Finset.univ : Finset (Requirement b)).card := by
    simpa only [Finset.card_univ, card_requirement] using Nat.mul_le_mul_left 4 hsize
  rw [SmallFamilyEnumeration.four_decision_preserved available id
    (Finset.univ : Finset (Requirement b)) ell hell hsize'
    (fun _ _ => Finset.subset_univ _)
    (fun s hs => (setFamily_set_card board s (havailable hs)).le)]
  change (∃ C ∈ containers available ell,
    SetCoverSparsification.Feasible C id Finset.univ (b ^ 4)) ↔ _
  apply exists_congr
  intro C
  apply and_congr_right
  intro hC
  rw [feasible_iff,
    SparseCoverApplication.formulaFin_satisfiable_iff_boundedCover board C
      (((container_bounds board available havailable ell hell hsize).2 C hC).1.trans havailable)]
  rfl

abbrev branch (available : Family b) : Formula := SparsifiedSudoku.branch available

def formulas (available : Family b) (ell : ℕ) : Finset Formula :=
  (containers available ell).image branch

theorem formulas_card_lt (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    (formulas available ell).card < degree b ell ^ ell :=
  (Finset.card_image_le).trans_lt
    (container_bounds board available havailable ell hell hsize).1

theorem formulas_correct (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    (∃ F ∈ formulas available ell, SAT.Satisfiable F.2) ↔ Feasible available := by
  rw [feasible_iff_some_formula board available havailable ell hell hsize]
  constructor
  · rintro ⟨F, hF, hs⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
    exact ⟨C, hC, hs⟩
  · rintro ⟨C, hC, hs⟩
    exact ⟨branch C, Finset.mem_image.mpr ⟨C, hC, rfl⟩, hs⟩

theorem formulas_width (available : Family b) (ell : ℕ) (F : Formula)
    (hF : F ∈ formulas available ell) : SAT.WidthAtMost 3 F.2 := by
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hF
  exact SparseCoverApplication.formulaFin_width C

theorem formulas_density (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas available ell) : F.2.card ≤ 4 * F.1 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  exact SparseCoverApplication.formulaFin_clause_count_le_four_variables board C
    (((container_bounds board available havailable ell hell hsize).2 C hC).1.trans havailable)

theorem formula_variable_count_global (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas available ell) : F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  have hsub := ((container_bounds board available havailable ell hell hsize).2 C hC).1.trans havailable
  exact (SparseCoverApplication.formula_variable_bounds board C hsub (b ^ 6)
    ((Finset.card_le_card hsub).trans (setFamily_card_le board))).2

theorem formula_variable_bounds (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas available ell) :
    4 * b ^ 4 ≤ F.1 ∧ F.1 ≤ 10 * ell * degree b ell + 4 * b ^ 4 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  have hb := (container_bounds board available havailable ell hell hsize).2 C hC
  have h := SparseCoverApplication.formula_variable_bounds board C (hb.1.trans havailable)
    (2 * ell * degree b ell) hb.2.le
  dsimp only [branch, SparsifiedSudoku.branch]
  constructor
  · exact h.1
  · calc
      _ ≤ 5 * (2 * ell * degree b ell) + 4 * b ^ 4 := h.2
      _ = _ := by ring

theorem formula_clause_count_le (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas available ell) :
    F.2.card ≤ 32 * ell * degree b ell + 8 * b ^ 4 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  have hb := (container_bounds board available havailable ell hell hsize).2 C hC
  have h := SparseCoverApplication.formulaFin_clause_count_le board C (hb.1.trans havailable)
  dsimp only [branch, SparsifiedSudoku.branch]
  calc
    _ ≤ 16 * C.card + 8 * b ^ 4 := h
    _ ≤ 16 * (2 * ell * degree b ell) + 8 * b ^ 4 := by omega
    _ = _ := by ring

def scheduledFormulas (available : Family b) : Finset Formula :=
  formulas available (ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4))

def totalFormulas (available : Family b) : Finset Formula :=
  let ell := ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4)
  if 0 < ell ∧ ell ≤ b ^ 4 then scheduledFormulas available
  else {branch available}

/-- Every query made by deletion search has this unconditional reduction
correctness theorem, even if it is not the encoding of another clue board. -/
theorem totalFormulas_correct (board : Board b) (available : Family b)
    (havailable : available ⊆ setFamily board) :
    (∃ F ∈ totalFormulas available, SAT.Satisfiable F.2) ↔ Feasible available := by
  dsimp only [totalFormulas]
  split
  · next h => exact formulas_correct board available havailable _ h.1 h.2
  · simp only [Finset.mem_singleton, exists_eq_left, branch, SparsifiedSudoku.branch]
    exact SparseCoverApplication.formulaFin_satisfiable_iff_boundedCover board available havailable

theorem totalFormulas_width (available : Family b) (F : Formula)
    (hF : F ∈ totalFormulas available) : SAT.WidthAtMost 3 F.2 := by
  dsimp only [totalFormulas] at hF
  split at hF
  · exact formulas_width available _ F hF
  · obtain rfl := Finset.mem_singleton.mp hF
    exact SparseCoverApplication.formulaFin_width _

theorem universeSize_tendsto :
    Tendsto (fun b : ℕ => 4 * b ^ 4) atTop atTop := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  exact tendsto_atTop_mono (fun b => by omega) hp

theorem eventually_totalFormulas_eq_scheduled :
    ∀ᶠ b : ℕ in atTop, ∀ available : Family b,
      totalFormulas available = scheduledFormulas available := by
  filter_upwards [universeSize_tendsto.eventually
    ComputableContainerSchedule.eventually_fingerprint_parameters] with b hb available
  simp only [totalFormulas, hb.1,
    show ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) ≤ b ^ 4 by omega,
    and_self, ↓reduceIte]

/-- The same finite threshold works simultaneously for all boards and all
their retained subfamilies. No size promise about a queried family is added. -/
theorem eventually_scheduled_variable_bounds :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b, ∀ available : Family b,
      available ⊆ setFamily board → ∀ F ∈ scheduledFormulas available,
        4 * b ^ 4 ≤ F.1 ∧
          (F.1 : ℝ) ≤ SparsifierRuntime.sparseSizeBound 161 (4 * b ^ 4) := by
  filter_upwards [universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_fingerprint_parameters,
    universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_encodedSize_bound]
    with b hb he board available havailable F hF
  have hv := formula_variable_bounds board available havailable _ hb.1 (by omega) F hF
  have heq : 10 * ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) *
      degree b (ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4)) + 4 * b ^ 4 =
      ComputableContainerSchedule.encodedSize (4 * b ^ 4) := by
    unfold ComputableContainerSchedule.encodedSize ComputableContainerSchedule.degree degree
    ring
  rw [heq] at hv
  exact ⟨hv.1, (Nat.cast_le.mpr hv.2).trans he.2⟩

theorem eventually_scheduled_satExponent_le :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b, ∀ available : Family b,
      available ⊆ setFamily board → ∀ F ∈ scheduledFormulas available,
        SparsifierRuntime.satExponent F.1 ≤
          644 * ((4 * b ^ 4 : ℕ) : ℝ) * SparsifierRuntime.composedRate (4 * b ^ 4) := by
  filter_upwards [eventually_scheduled_variable_bounds,
    universeSize_tendsto.eventually
      (SparsifierRuntime.eventually_satExponent_le 161 (by norm_num))]
    with b hb he board available havailable F hF
  have hv := hb board available havailable F hF
  simpa only [show (4 : ℝ) * 161 = 644 by norm_num] using he F.1 hv.1 hv.2

theorem eventually_log_family_card_succ_le :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b, ∀ available : Family b,
      available ⊆ setFamily board →
        Real.log ((scheduledFormulas available).card + 1 : ℝ) ≤
          8 * ((4 * b ^ 4 : ℕ) : ℝ) *
            ComputableContainerSchedule.fingerprintRate (4 * b ^ 4) := by
  filter_upwards [universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_fingerprint_parameters,
    universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_fingerprint_log_le]
    with b hb hl board available havailable
  have hcard := formulas_card_lt board available havailable
    (ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4)) hb.1 (by omega)
  have hs : (scheduledFormulas available).card + 1 ≤
      ComputableContainerSchedule.degree (4 * b ^ 4) ^
        ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) := hcard
  have hlog : Real.log ((scheduledFormulas available).card + 1 : ℝ) ≤
      Real.log ((ComputableContainerSchedule.degree (4 * b ^ 4) ^
        ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hs
  exact hlog.trans hl

end

end Sudoku.RestrictedSparsifiedSudoku
