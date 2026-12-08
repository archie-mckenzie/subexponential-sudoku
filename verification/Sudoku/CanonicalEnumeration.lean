import Sudoku.CanonicalCover
import Mathlib.Data.Finset.Option

/-!
# Enumerating small canonical covers by their covered universes

This finite procedure invokes a recovery routine once for each universe of
at most `k * ell` elements, retaining recovered covers of size at most `ell`.
Its correctness uses the explicitly stated specification of that routine.
`SmallFamilyEnumeration` supplies the dynamic-programming implementation.
This module counts candidate universes and outputs, not machine steps.
-/

namespace Sudoku.CanonicalEnumeration

open CanonicalCover
open scoped BigOperators

variable {E U : Type*} [DecidableEq E] [DecidableEq U]

/-- The small requirement universes queried by the enumerator. -/
def targets (ground : Finset U) (k ell : ℕ) : Finset (Finset U) :=
  (Finset.range (k * ell + 1)).biUnion (fun j => ground.powersetCard j)

theorem mem_targets (ground : Finset U) (k ell : ℕ) (y : Finset U) :
    y ∈ targets ground k ell ↔ y ⊆ ground ∧ y.card ≤ k * ell := by
  simp only [targets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  constructor
  · rintro ⟨j, hj, hy, hcard⟩
    exact ⟨hy, by omega⟩
  · rintro ⟨hy, hcard⟩
    exact ⟨y.card, by omega, hy, rfl⟩

/-- Specification of the direct fixed-cardinality enumeration. The
implementation does not first construct all `2^ground.card` subsets. -/
theorem targets_eq_filter (ground : Finset U) (k ell : ℕ) :
    targets ground k ell = ground.powerset.filter (fun y => y.card ≤ k * ell) := by
  ext y
  simp only [mem_targets, Finset.mem_filter, Finset.mem_powerset]

/-- At most one candidate is returned by the recovery routine for each
small requirement universe. -/
def enumerate (recover : Finset U → Option (Finset E))
    (ground : Finset U) (k ell : ℕ) : Finset (Finset E) :=
  ((targets ground k ell).biUnion (fun y => (recover y).toFinset)).filter
    (fun c => c.card ≤ ell)

theorem mem_enumerate (recover : Finset U → Option (Finset E))
    (ground : Finset U) (k ell : ℕ) (chosen : Finset E) :
    chosen ∈ enumerate recover ground k ell ↔
      (∃ y ∈ targets ground k ell, recover y = some chosen) ∧ chosen.card ≤ ell := by
  simp only [enumerate, Finset.mem_filter, Finset.mem_biUnion,
    Option.mem_toFinset, Option.mem_def]

/-- Enumerating unions recovers precisely the small canonical family.
No powerset of the available set indices occurs in the enumeration code. -/
theorem enumerate_eq_small_family
    (available : Finset E) (edge : E → Finset U) (weight : E → ℕ)
    (recover : Finset U → Option (Finset E))
    (hsound : ∀ y c, recover y = some c →
      IsCanonical available edge weight c ∧ covered edge c = y)
    (hcomplete : ∀ c, IsCanonical available edge weight c →
      recover (covered edge c) = some c)
    (ground : Finset U) (k ell : ℕ)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k) :
    enumerate recover ground k ell =
      (family available edge weight).filter (fun c => c.card ≤ ell) := by
  ext c
  rw [mem_enumerate, Finset.mem_filter, mem_family]
  constructor
  · rintro ⟨⟨y, _, hy⟩, hc⟩
    exact ⟨(hsound y c hy).1, hc⟩
  · rintro ⟨hc, hsize⟩
    refine ⟨⟨covered edge c, ?_, hcomplete c hc⟩, hsize⟩
    refine (mem_targets ground k ell _).mpr ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu
      exact hin e (hc.1 he) hue
    · exact (covered_card_le edge c k (fun e he => hwidth e (hc.1 he))).trans
        (Nat.mul_le_mul_left k hsize)

/-- The enumerator outputs at most one family per queried universe. This
bound holds for any recovery routine, independently of correctness. -/
theorem enumerate_card_le (recover : Finset U → Option (Finset E))
    (ground : Finset U) (k ell : ℕ) :
    (enumerate recover ground k ell).card ≤ (targets ground k ell).card := by
  calc
    _ ≤ ((targets ground k ell).biUnion (fun y => (recover y).toFinset)).card :=
      Finset.card_filter_le _ _
    _ ≤ ∑ y ∈ targets ground k ell, (recover y).toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ targets ground k ell, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro y _
      cases recover y <;> simp
    _ = _ := by simp

theorem targets_card_le_binomial (ground : Finset U) (k ell : ℕ) :
    (targets ground k ell).card ≤
      ∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j := by
  rw [targets_eq_filter]
  exact bounded_powerset_card_le ground (k * ell)

theorem enumerate_card_le_binomial (recover : Finset U → Option (Finset E))
    (ground : Finset U) (k ell : ℕ) :
    (enumerate recover ground k ell).card ≤
      ∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j :=
  (enumerate_card_le recover ground k ell).trans (targets_card_le_binomial ground k ell)

/-- Evaluate the recovery routine once for each already-generated target,
retaining covers with at most `ell` sets. Each iteration adds the returned
recovery charge and one abstract cardinality/filter charge. Target generation,
set cardinality implementations, and bit costs are not charged here. -/
def run (recover : Finset U → Option (Finset E) × ℕ) (ell : ℕ) :
    List (Finset U) → List (Finset E) × ℕ
  | [] => ([], 0)
  | y :: ys =>
    let query := recover y
    let rest := run recover ell ys
    let kept := match query.1 with
      | none => rest.1
      | some c => if c.card ≤ ell then c :: rest.1 else rest.1
    (kept, query.2 + 1 + rest.2)

/-- The charged fold implements the finite enumeration on its supplied
target list, including lists with repeated targets. -/
theorem run_output (recover : Finset U → Option (Finset E) × ℕ) (ell : ℕ)
    (ys : List (Finset U)) :
    (run recover ell ys).1.toFinset =
      (ys.toFinset.biUnion (fun y => (recover y).1.toFinset)).filter
        (fun c => c.card ≤ ell) := by
  induction ys with
  | nil => simp [run]
  | cons y ys ih =>
    cases hquery : (recover y).1 with
    | none => simp [run, hquery, ih]
    | some c =>
      by_cases hc : c.card ≤ ell <;>
        simp [run, hquery, hc, ih, Finset.filter_insert]

/-- Every supplied target contributes one backend call and one abstract
filter charge. The inequality follows the actual fold. -/
theorem run_work_le (recover : Finset U → Option (Finset E) × ℕ) (ell : ℕ)
    (ys : List (Finset U)) (T : ℕ)
    (hcost : ∀ y ∈ ys, (recover y).2 ≤ T) :
    (run recover ell ys).2 ≤ ys.length * (T + 1) := by
  induction ys with
  | nil => simp [run]
  | cons y ys ih =>
    have hhead := hcost y List.mem_cons_self
    have htail := ih (fun z hz => hcost z (List.mem_cons_of_mem _ hz))
    simp only [run, List.length_cons]
    calc
      _ ≤ T + 1 + ys.length * (T + 1) := by omega
      _ = (ys.length + 1) * (T + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Running the charged fold on the direct small-universe enumeration has
exactly the same cover output as `enumerate`. -/
theorem run_targets_output (recover : Finset U → Option (Finset E) × ℕ)
    (ground : Finset U) (k ell : ℕ) :
    (run recover ell (targets ground k ell).toList).1.toFinset =
      enumerate (fun y => (recover y).1) ground k ell := by
  rw [run_output]
  simp only [Finset.toList_toFinset, enumerate]

theorem run_targets_work_le (recover : Finset U → Option (Finset E) × ℕ)
    (ground : Finset U) (k ell T : ℕ)
    (hcost : ∀ y ∈ targets ground k ell, (recover y).2 ≤ T) :
    (run recover ell (targets ground k ell).toList).2 ≤
      (targets ground k ell).card * (T + 1) := by
  simpa only [Finset.length_toList] using run_work_le recover ell
    (targets ground k ell).toList T
    (fun y hy => hcost y (Finset.mem_toList.mp hy))

end Sudoku.CanonicalEnumeration
