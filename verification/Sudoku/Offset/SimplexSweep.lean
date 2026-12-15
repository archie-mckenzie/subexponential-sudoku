import Sudoku.Offset.SimplexSweepTargets
import Sudoku.Offset.SimplexSweepBudget
import Sudoku.Offset.SimplexSweepRootRun

/-! Raw clues and two sets of pins to bounded-degree placement masks,
with a uniform lower-order allowance at the KKN scale. -/

namespace Sudoku.Frontier.SimplexSweep

open Finset Filter Asymptotics ThirdDigitJoin

variable {b : ℕ}

noncomputable def work (b : ℕ) := allowance SimplexSweepGreedy.coefficient b

theorem work_bound (B : Board b) (R U : Finset (Candidate b)) :
    charged SimplexSweepGreedy.coefficient B R U ≤ work b :=
  charge_bound _ B R U

theorem count_le_work (b : ℕ) : count b ≤ work b := by
  let B : Board b := fun _ => none
  refine le_trans ?_ (work_bound B ∅ ∅)
  unfold charged
  exact Nat.le_add_left _ _

theorem card_le_work (B : Board b) (R U : Finset (Candidate b)) :
    (leaves B R U).card ≤ work b := (card_le ..).trans (count_le_work b)

theorem work_pos (b : ℕ) : 0 < work b :=
  lt_of_lt_of_le (Nat.mul_pos (pow_pos (degree_pos _) _) (pow_pos (Nat.succ_pos _) _))
    (count_le_work b)

theorem rate :
    (fun b : ℕ => Real.log ((work b:ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) :=
  allowance_small _

private theorem allowance_power (a d : ℕ) :
    (fun b : ℕ => Real.log ((((allowance a b)^d:ℕ):ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) := by
  let c := (100 + a) * 2^24
  apply SimplexSweepCombine.small (c^d) (144*d)
  filter_upwards [eventually_scheduled] with b h
  rw [pow_mul _ 144 d, ← mul_pow]
  apply Nat.pow_le_pow_left
  unfold allowance base scale treeCap depth
  rw [ite_eq_left h, mul_pow (2:ℕ), ← pow_mul, ← Nat.mul_assoc]
  exact le_rfl

/-- Include arbitrary fixed polynomial overhead in the total work.
In particular an explicit list can be sorted or deduplicated. -/
theorem polynomial_rate (d : ℕ) :
    (fun b : ℕ => Real.log ((((work b)^d:ℕ):ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) := allowance_power _ _

/-- A concrete traversal of small requirement subsets, followed by the
weighted DP, gives exactly the fingerprint input to the greedy machine. -/
noncomputable def runDP (B : Board b) (R U : Finset (Candidate b)) :=
  CanonicalEnumeration.run (fun target => SmallFamilyEnumeration.recover target
    candidateEdge (PackedExceptionWeight.weight (tie b) (tie b))
      (PackedExceptionCanonical.eligible B R U))
    (PackedExceptionSchedule.ell (size b)) (SimplexSweepTargets.generate b).1

theorem runDP_spec (B : Board b) (R U : Finset (Candidate b)) (h : scheduled b) :
    (runDP B R U).1.toFinset = fingerprints B R U ∧
    (runDP B R U).2 = dpWork B R U ∧
    (SimplexSweepTargets.generate b).2 ≤ targetAllowance b := by
  have eq := SimplexSweepTargets.run_eq b (fun target => SmallFamilyEnumeration.recover target
    candidateEdge (PackedExceptionWeight.weight (tie b) (tie b))
      (PackedExceptionCanonical.eligible B R U))
    (PackedExceptionSchedule.ell (size b))
  refine ⟨eq.1,?_,SimplexSweepTargets.visits_le h.1⟩
  rw [dpWork, ite_eq_left h]
  exact eq.2

theorem sparse (B : Board b) (R U : Finset (Candidate b)) :
    (leaves B R U).card ≤ work b ∧
    (∀ C ∈ leaves B R U, C ⊆ PackedExceptionCanonical.eligible B R U ∧
      ∀ r : Requirement b, (C.filter fun a => r ∈ candidateEdge a).card ≤
        (Nat.log 2 (4*b^4+16)+1)^8) ∧
    ((∃ f, Joint B R U f) ↔
      ∃ C ∈ leaves B R U, ∃ f : Completion b, IsSolution B f ∧ candidateSet f ⊆ C) :=
  ⟨card_le_work ..,fun _ h => ⟨eligible h,degree_le h⟩,iff_solvable ..⟩

end Sudoku.Frontier.SimplexSweep
