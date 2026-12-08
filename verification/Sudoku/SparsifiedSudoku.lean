import Sudoku.SetCoverSparsification
import Sudoku.SmallFamilyEnumeration
import Sudoku.SparseCoverApplication
import Sudoku.IntegerContainerSchedule
import Sudoku.ComputableContainerSchedule

/-!
# Sudoku as a finite disjunction of sparse width-three formulas

The concrete Set Cover containers preserve a minimum cover. The tight
four-incidence Sudoku reduction turns each retained budgeted cover into an
exact selection, which the sequential CNF encoder represents. Thus the
finite disjunction below is correct without any SAT-oracle assumption.

This module proves finite output sizes and satisfiability equivalence. The
finite ordering and variable relabeling are semantic constructions; their
executable indexing, serialization, and total bit-runtime are separate.
-/

namespace Sudoku.SparsifiedSudoku

open SetCoverReduction
open OAI.Algorithms.SubexponentialSAT

noncomputable section

variable {b : ℕ}

/-- Fix the colex order after indexing the requirement universe. This does
not enumerate the complete type of requirement subsets. The canonical
weights are indexed only by the available family. -/
private noncomputable abbrev familyOrder (b : ℕ) : LinearOrder (Finset (Requirement b)) :=
  let e := Fintype.equivFin (Requirement b)
  LinearOrder.lift' (fun s : Finset (Requirement b) => toColex (s.image e))
    (fun _ _ h => Finset.image_injective e.injective (toColex.injective h))

local instance : LinearOrder (Finset (Requirement b)) := familyOrder b

def containers (board : Board b) (ell : ℕ) :
    Finset (Finset (Finset (Requirement b))) :=
  SmallFamilyEnumeration.fourContainers (setFamily board) id Finset.univ ell

def degree (b ell : ℕ) : ℕ := ContainerEntropy.degree (4 * b ^ 4) ell

/-- The constructed containers use the DP enumeration of small canonical
covers; equality to the conceptual full-family version transfers its proof. -/
theorem containers_eq (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    containers board ell = SetCoverSparsification.fourContainers
      (setFamily board) id (Finset.univ : Finset (Requirement b)) ell := by
  apply SmallFamilyEnumeration.fourContainers_eq _ _ _ _ hell
  · simpa only [Finset.card_univ, card_requirement] using Nat.mul_le_mul_left 4 hsize
  · exact fun _ _ => Finset.subset_univ _
  · exact fun s hs => (setFamily_set_card board s hs).le

theorem container_bounds (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    (containers board ell).card < degree b ell ^ ell ∧
      ∀ C ∈ containers board ell,
        C ⊆ setFamily board ∧ C.card < 2 * ell * degree b ell := by
  have hsize' : 4 * ell ≤ (Finset.univ : Finset (Requirement b)).card := by
    simpa only [Finset.card_univ, card_requirement] using Nat.mul_le_mul_left 4 hsize
  have h := SetCoverSparsification.four_container_bounds (setFamily board) id
    (Finset.univ : Finset (Requirement b)) ell hell hsize'
    (fun _ _ => Finset.subset_univ _) (fun s hs => (setFamily_set_card board s hs).le)
  simpa only [containers_eq board ell hell hsize, degree,
    Finset.card_univ, card_requirement] using
    And.intro h.1 h.2.1

theorem feasible_iff (available : Finset (Finset (Requirement b))) :
    SetCoverSparsification.Feasible available id Finset.univ (b ^ 4) ↔
      ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧
        ∀ u : Requirement b, ∃ s ∈ chosen, u ∈ s := by
  constructor
  · rintro ⟨chosen, hs, hcover, hcard⟩
    refine ⟨chosen, hs, hcard, ?_⟩
    intro u
    exact Finset.mem_biUnion.mp (hcover (Finset.mem_univ u))
  · rintro ⟨chosen, hs, hcard, hcover⟩
    refine ⟨chosen, hs, ?_, hcard⟩
    intro u _
    exact Finset.mem_biUnion.mpr (hcover u)

theorem solution_iff_feasible (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      SetCoverSparsification.Feasible (setFamily board) id Finset.univ (b ^ 4) := by
  rw [hasSolution_iff_setCover, feasible_iff]
  constructor
  · rintro ⟨chosen, hs, hcover, hcard⟩
    exact ⟨chosen, hs, hcard, hcover⟩
  · rintro ⟨chosen, hs, hcard, hcover⟩
    exact ⟨chosen, hs, hcover, hcard⟩

/-- One of the actual sparse formulas is satisfiable exactly when the
original board has a completion. -/
theorem solution_iff_some_formula (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ C ∈ containers board ell,
        SAT.Satisfiable (SparseCoverApplication.formulaFin C) := by
  rw [solution_iff_feasible]
  have hsize' : 4 * ell ≤ (Finset.univ : Finset (Requirement b)).card := by
    simpa only [Finset.card_univ, card_requirement] using Nat.mul_le_mul_left 4 hsize
  rw [SmallFamilyEnumeration.four_decision_preserved (setFamily board) id
    (Finset.univ : Finset (Requirement b)) ell hell hsize'
    (fun _ _ => Finset.subset_univ _) (fun s hs => (setFamily_set_card board s hs).le)]
  change (∃ C ∈ containers board ell,
    SetCoverSparsification.Feasible C id Finset.univ (b ^ 4)) ↔ _
  apply exists_congr
  intro C
  apply and_congr_right
  intro hC
  rw [feasible_iff,
    SparseCoverApplication.formulaFin_satisfiable_iff_boundedCover board C
      ((container_bounds board ell hell hsize).2 C hC).1]

/-- A formula carries its number of variables, allowing a finite family
whose different branches have different variable counts. -/
abbrev Formula := Σ n : ℕ, SAT.CNF (Fin n)

def branch (available : Finset (Finset (Requirement b))) : Formula :=
  ⟨Fintype.card (SparseCoverCNF.Var (SparseCoverApplication.rows available)),
    SparseCoverApplication.formulaFin available⟩

def formulas (board : Board b) (ell : ℕ) : Finset Formula :=
  (containers board ell).image branch

theorem formulas_card_lt (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    (formulas board ell).card < degree b ell ^ ell :=
  (Finset.card_image_le).trans_lt (container_bounds board ell hell hsize).1

/-- This is the unconditional finite sparsification correctness theorem.
No theorem asserting that a SAT solver exists is a premise. -/
theorem formulas_correct (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) :
    (∃ F ∈ formulas board ell, SAT.Satisfiable F.2) ↔
      ∃ f : Completion b, IsSolution board f := by
  rw [solution_iff_some_formula board ell hell hsize]
  constructor
  · rintro ⟨F, hF, hs⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
    exact ⟨C, hC, hs⟩
  · rintro ⟨C, hC, hs⟩
    exact ⟨branch C, Finset.mem_image.mpr ⟨C, hC, rfl⟩, hs⟩

theorem formulas_width (board : Board b) (ell : ℕ) (F : Formula)
    (hF : F ∈ formulas board ell) : SAT.WidthAtMost 3 F.2 := by
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hF
  exact SparseCoverApplication.formulaFin_width C

theorem formulas_density (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas board ell) : F.2.card ≤ 4 * F.1 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  exact SparseCoverApplication.formulaFin_clause_count_le_four_variables board C
    ((container_bounds board ell hell hsize).2 C hC).1

theorem formula_variable_count_global (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas board ell) : F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  have hsub := ((container_bounds board ell hell hsize).2 C hC).1
  exact (SparseCoverApplication.formula_variable_bounds board C hsub (b ^ 6)
    ((Finset.card_le_card hsub).trans (setFamily_card_le board))).2

/-- The endpoint variable for every original requirement is included,
even when that requirement has no remaining candidate. -/
theorem formula_variable_bounds (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas board ell) :
    4 * b ^ 4 ≤ F.1 ∧ F.1 ≤ 10 * ell * degree b ell + 4 * b ^ 4 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  have hb := (container_bounds board ell hell hsize).2 C hC
  have h := SparseCoverApplication.formula_variable_bounds board C hb.1
    (2 * ell * degree b ell) hb.2.le
  dsimp only [branch]
  constructor
  · exact h.1
  · calc
      _ ≤ 5 * (2 * ell * degree b ell) + 4 * b ^ 4 := h.2
      _ = _ := by ring

theorem formula_clause_count_le (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas board ell) :
    F.2.card ≤ 32 * ell * degree b ell + 8 * b ^ 4 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  have hb := (container_bounds board ell hell hsize).2 C hC
  have h := SparseCoverApplication.formulaFin_clause_count_le board C hb.1
  dsimp only [branch]
  calc
    _ ≤ 16 * C.card + 8 * b ^ 4 := h
    _ ≤ 16 * (2 * ell * degree b ell) + 8 * b ^ 4 := by omega
    _ = _ := by ring

/-- The actual integer fingerprint schedule, specialized to the original
`4*b^4` requirement universe. -/
def scheduledFormulas (board : Board b) : Finset Formula :=
  formulas board (IntegerContainerSchedule.fingerprintLimit (4 * b ^ 4))

/-- A finite reduction at any integer parameter, with a full-formula
fallback when the container prerequisites are not met. -/
def formulasWithFallback (board : Board b) (ell : ℕ) : Finset Formula :=
  if 0 < ell ∧ ell ≤ b ^ 4 then formulas board ell
  else {branch (setFamily board)}

theorem formulasWithFallback_correct (board : Board b) (ell : ℕ) :
    (∃ F ∈ formulasWithFallback board ell, SAT.Satisfiable F.2) ↔
      ∃ f : Completion b, IsSolution board f := by
  dsimp only [formulasWithFallback]
  split
  · next h => exact formulas_correct board ell h.1 h.2
  · simp only [Finset.mem_singleton, exists_eq_left, branch]
    exact SparseCoverApplication.full_formula_correct board

theorem formulasWithFallback_width (board : Board b) (ell : ℕ) (F : Formula)
    (hF : F ∈ formulasWithFallback board ell) : SAT.WidthAtMost 3 F.2 := by
  dsimp only [formulasWithFallback] at hF
  split at hF
  · exact formulas_width board ell F hF
  · obtain rfl := Finset.mem_singleton.mp hF
    exact SparseCoverApplication.formulaFin_width _

/-- This endpoint selects its parameter using only natural-number
logarithms and division. The finite-set indexing is still semantic. -/
def computableParameterFormulas (board : Board b) : Finset Formula :=
  formulasWithFallback board (ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4))

theorem computableParameterFormulas_correct (board : Board b) :
    (∃ F ∈ computableParameterFormulas board, SAT.Satisfiable F.2) ↔
      ∃ f : Completion b, IsSolution board f :=
  formulasWithFallback_correct board _

theorem computableParameterFormulas_width (board : Board b) (F : Formula)
    (hF : F ∈ computableParameterFormulas board) : SAT.WidthAtMost 3 F.2 :=
  formulasWithFallback_width board _ F hF

/-- Small sizes use the single full exact-cover encoding. This defines the
finite reduction for every block side, including zero. -/
def totalFormulas (board : Board b) : Finset Formula :=
  let ell := IntegerContainerSchedule.fingerprintLimit (4 * b ^ 4)
  if 0 < ell ∧ ell ≤ b ^ 4 then scheduledFormulas board
  else {branch (setFamily board)}

theorem totalFormulas_correct (board : Board b) :
    (∃ F ∈ totalFormulas board, SAT.Satisfiable F.2) ↔
      ∃ f : Completion b, IsSolution board f := by
  dsimp only [totalFormulas]
  split
  · next h => exact formulas_correct board _ h.1 h.2
  · simp only [Finset.mem_singleton, exists_eq_left, branch]
    exact SparseCoverApplication.full_formula_correct board

theorem totalFormulas_width (board : Board b) (F : Formula)
    (hF : F ∈ totalFormulas board) : SAT.WidthAtMost 3 F.2 := by
  dsimp only [totalFormulas] at hF
  split at hF
  · exact formulas_width board _ F hF
  · obtain rfl := Finset.mem_singleton.mp hF
    exact SparseCoverApplication.formulaFin_width _

private theorem universeSize_tendsto :
    Filter.Tendsto (fun b : ℕ => 4 * b ^ 4) Filter.atTop Filter.atTop := by
  have hp : Filter.Tendsto (fun b : ℕ => b ^ 4) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by decide : 4 ≠ 0)
  exact Filter.tendsto_atTop_mono (fun b => by omega) hp

theorem eventually_computableParameterFormulas_eq :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ board : Board b,
      computableParameterFormulas board = formulas board
        (ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4)) := by
  filter_upwards [universeSize_tendsto.eventually
    ComputableContainerSchedule.eventually_fingerprint_parameters] with b hb board
  simp only [computableParameterFormulas, formulasWithFallback, hb.1,
    show ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) ≤ b ^ 4 by omega,
    and_self, ↓reduceIte]

theorem eventually_totalFormulas_eq_scheduled :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ board : Board b,
      totalFormulas board = scheduledFormulas board := by
  filter_upwards [universeSize_tendsto.eventually
    IntegerContainerSchedule.eventually_fingerprint_parameters] with b hb board
  simp only [totalFormulas, hb.1, show IntegerContainerSchedule.fingerprintLimit
    (4 * b ^ 4) ≤ b ^ 4 by omega, and_self, ↓reduceIte]

theorem eventually_scheduled_correct :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ board : Board b,
      (∃ F ∈ scheduledFormulas board, SAT.Satisfiable F.2) ↔
        ∃ f : Completion b, IsSolution board f := by
  filter_upwards [universeSize_tendsto.eventually
    IntegerContainerSchedule.eventually_fingerprint_parameters] with b hb board
  exact formulas_correct board _ hb.1 (by omega)

/-- The size of every concrete generated formula satisfies the sparse
size premise needed by the runtime transfer theorem. -/
theorem eventually_scheduled_variable_bounds :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ board : Board b, ∀ F ∈ scheduledFormulas board,
      4 * b ^ 4 ≤ F.1 ∧
        (F.1 : ℝ) ≤ SparsifierRuntime.sparseSizeBound 161 (4 * b ^ 4) := by
  filter_upwards [universeSize_tendsto.eventually
      IntegerContainerSchedule.eventually_fingerprint_parameters,
    universeSize_tendsto.eventually
      IntegerContainerSchedule.eventually_encodedSize_bound] with b hb he board F hF
  have hv := formula_variable_bounds board _ hb.1 (by omega) F hF
  have heq : 10 * IntegerContainerSchedule.fingerprintLimit (4 * b ^ 4) *
      degree b (IntegerContainerSchedule.fingerprintLimit (4 * b ^ 4)) + 4 * b ^ 4 =
      IntegerContainerSchedule.encodedSize (4 * b ^ 4) := by
    unfold IntegerContainerSchedule.encodedSize IntegerContainerSchedule.degree degree
    ring
  rw [heq] at hv
  exact ⟨hv.1, (Nat.cast_le.mpr hv.2).trans he.2⟩

/-- This bounds the analytic SAT exponent at each formula's actual variable
count. It does not rely on unproved monotonicity in that count, and does not
itself assert that preprocessing or a SAT program has this running time. -/
theorem eventually_scheduled_satExponent_le :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ board : Board b, ∀ F ∈ scheduledFormulas board,
      SparsifierRuntime.satExponent F.1 ≤
        644 * ((4 * b ^ 4 : ℕ) : ℝ) * SparsifierRuntime.composedRate (4 * b ^ 4) := by
  filter_upwards [eventually_scheduled_variable_bounds,
    universeSize_tendsto.eventually
      (SparsifierRuntime.eventually_satExponent_le 161 (by norm_num))]
    with b hb he board F hF
  have hv := hb board F hF
  simpa only [show (4 : ℝ) * 161 = 644 by norm_num] using he F.1 hv.1 hv.2

end

end Sudoku.SparsifiedSudoku
