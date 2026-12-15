import Sudoku.Offset.SimplexSweepCore
import Sudoku.Offset.SimplexSweepCombine

/-! Uniform finite allowances for the raw sweep and the cost of its
entire list of masks. One coefficient is left free for the compiled
greedy-container routine. -/
namespace Sudoku.Frontier.SimplexSweep

open Finset Filter Asymptotics PackedExceptionSchedule

variable {b : ℕ}

theorem eventually_scheduled : ∀ᶠ b : ℕ in atTop, scheduled b := by
  have big : Tendsto size atTop atTop :=
    tendsto_atTop_mono (fun b : ℕ => show b^4 ≤ 4*b^4 by omega)
      (tendsto_pow_atTop (by decide))
  filter_upwards [big.eventually admissible, SimplexSweepRate.eventually_capacity]
    with b h cap
  exact ⟨h.2,cap⟩

def fpCap (b : ℕ) := degree (size b)^ell (size b)
def treeCap (b : ℕ) := (b^6 + 1)^depth b
def scale (b : ℕ) := (b+1) * enumeration (size b) * treeCap b
def base (b : ℕ) := 2 * scale b ^ 6

/-- The target list generator and charged DP use different units.
The DP works on one explicit list of candidate placements. -/
noncomputable def dpWork (B : Board b) (R U : Finset (Candidate b)) : ℕ :=
  if scheduled b then
    (SmallFamilyEnumeration.enumerate (PackedExceptionCanonical.eligible B R U)
      candidateEdge (PackedExceptionWeight.weight (tie b) (tie b)) univ 4 (ell (size b))).2
  else 0

def targetAllowance (b : ℕ) := (2*size b+1) * fpCap b
def greedyAllowance (c b : ℕ) := c * ((b^6+1)*(fpCap b+1))^12

noncomputable def branchWork (B : Board b) (R U : Finset (Candidate b)) : ℕ :=
  ∑ A ∈ roots B R U, SimplexSweepBranch.work B A (limit b) (depth b)

/-- The polynomial first term pads raw screening and producing weights.
The last term counts all mask outputs, including repeated branch visits. -/
noncomputable def charged (c : ℕ) (B : Board b) (R U : Finset (Candidate b)) :=
  10 * (b^6+1)^3 + targetAllowance b + dpWork B R U +
    greedyAllowance c b + branchWork B R U + count b

def allowance (c b : ℕ) := (100+c) * base b ^ 24

theorem scale_bounds (b : ℕ) :
    1 ≤ scale b ∧ b+1 ≤ scale b ∧ enumeration (size b) ≤ scale b ∧ treeCap b ≤ scale b := by
  have e : 0 < enumeration (size b) :=
    Nat.mul_pos (by positivity) (pow_pos (degree_pos _) _)
  have t : 0 < treeCap b := pow_pos (Nat.succ_pos _) _
  have pl : 0 < b + 1 := Nat.succ_pos _
  unfold scale
  exact ⟨Nat.mul_pos (Nat.mul_pos pl e) t,
    (Nat.le_mul_of_pos_right _ e).trans (Nat.le_mul_of_pos_right _ t),
    (Nat.le_mul_of_pos_left _ pl).trans (Nat.le_mul_of_pos_right _ t),
    Nat.le_mul_of_pos_left _ (Nat.mul_pos pl e)⟩

theorem base_bounds (b : ℕ) :
    1 ≤ base b ∧ b^6+1 ≤ base b ∧ size b ≤ 4 * base b ∧
    enumeration (size b) ≤ base b ∧ treeCap b ≤ base b ∧ fpCap b+1 ≤ base b := by
  obtain ⟨sp,sb,se,st⟩ := scale_bounds b
  have stp : scale b ≤ scale b ^ 6 := Nat.le_self_pow (by decide) _
  have high : scale b ≤ base b := stp.trans (Nat.le_mul_of_pos_left _ (by decide))
  have sp6 : 1 ≤ scale b ^ 6 := sp.trans stp
  have m : b^6 ≤ scale b ^ 6 := Nat.pow_le_pow_left (Nat.le_of_succ_le sb) _
  have n : b^4 ≤ scale b ^ 6 :=
    (Nat.pow_le_pow_left (Nat.le_of_succ_le sb) 4).trans
      (Nat.pow_le_pow_right sp (by decide))
  have hfp : fpCap b ≤ enumeration (size b) := by
    unfold fpCap enumeration
    exact (Nat.pow_le_pow_right (degree_pos _) (by omega :
      ell (size b) ≤ 2 * ell (size b))).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact ⟨sp.trans high, by unfold base; omega,
    Nat.mul_le_mul_left 4 (by unfold base; omega),se.trans high,st.trans high,
    by unfold base; omega⟩

theorem charge_bound (c : ℕ) (B : Board b) (R U : Finset (Candidate b)) :
    charged c B R U ≤ allowance c b := by
  let z := base b
  obtain ⟨pos,m,n,en,tr,fp⟩ := base_bounds b
  have f : fpCap b ≤ z := Nat.le_of_succ_le fp
  have pw (x : ℕ) (hx : x ≤ 24) : z^x ≤ z^24 := Nat.pow_le_pow_right pos hx
  have screening : 10 * (b^6+1)^3 ≤ 10 * z^24 :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left m 3).trans (pw 3 (by decide)))
  have targets : targetAllowance b ≤ 9 * z^24 := by
    have s : 2*size b+1 ≤ 9*z := by dsimp [z]; omega
    calc
      _ ≤ 9*z*z := Nat.mul_le_mul s f
      _ = 9*z^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pw 2 (by decide))
  have dp : dpWork B R U ≤ 8 * z^24 := by
    unfold dpWork
    split
    next h =>
      calc
        _ ≤ _ := weighted_work_bound _ _ h.1
        _ ≤ 8*z^2*z^8 := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m 2)) (Nat.pow_le_pow_left en 8)
        _ = 8*z^10 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (pw 10 (by decide))
    next => exact Nat.zero_le _
  have greedy : greedyAllowance c b ≤ c * z^24 := by
    have inner : (b^6+1)*(fpCap b+1) ≤ z^2 := (Nat.mul_le_mul m fp).trans_eq (sq z).symm
    unfold greedyAllowance
    rw [show 24 = (2:ℕ)*12 by decide, pow_mul z]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inner 12)
  have branched : branchWork B R U ≤ 6 * z^24 := by
    have sizeC : 4*b^4 + 2 ≤ 6 * z := by change size b + 2 ≤ _; dsimp [z]; omega
    calc
      _ ≤ ∑ _A ∈ roots B R U, z * (6*z*z) := by
        apply sum_le_sum
        exact fun A _ => (SimplexSweepBranch.work_le B A _ _).trans
          (Nat.mul_le_mul tr (Nat.mul_le_mul sizeC m))
      _ ≤ z * (z * (6*z*z)) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((root_card ..).trans f)
      _ = 6*z^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pw 4 (by decide))
  have final : count b ≤ z^24 :=
    ((Nat.mul_le_mul f tr).trans_eq (sq z).symm).trans (pw 2 (by decide))
  change charged c B R U ≤ (100+c)*z^24
  rw [add_mul]
  unfold charged
  omega

theorem allowance_small (c : ℕ) :
    (fun b => Real.log ((allowance c b:ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) := by
  apply SimplexSweepCombine.small ((100+c)*2^24) 144
  filter_upwards [eventually_scheduled] with b h
  unfold allowance base scale treeCap depth
  rw [ite_eq_left h, mul_pow (2:ℕ), ← pow_mul, ← Nat.mul_assoc]
  exact le_rfl

end Sudoku.Frontier.SimplexSweep
