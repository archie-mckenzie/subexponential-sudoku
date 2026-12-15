import Sudoku.Offset.SimplexSweep
import Sudoku.Offset.SimplexRate
import Sudoku.Offset.SimplexSizeFinite

/-! Aggregate the sweep, calls on the resulting masks and deletion recovery.
An arbitrary fixed polynomial factor in the raw board side is permitted. -/
namespace Sudoku.Frontier.SimplexRateFinal

open Filter Asymptotics SimplexSize
noncomputable section

/-- Sweep once. On each output mask charge one initial call and up to one
further call per candidate for the recovery of the grid. -/
def allMasks (b n : ℕ) := SimplexSweep.work b * (1 + (1+b^6) * n)

def total (C b b₀ : ℕ) :=
  allMasks b (2^SimplexRate.bits C (kOf b) (M C (kOf b) b) b₀)

/-- The query budget may vary by leaf, with fewer than the full
number of charged candidates on some branches. -/
theorem mask_cost {b n : ℕ} (B₀ : Board b) (R₀ U : Finset (Candidate b))
    (cost : Finset (Candidate b) → ℕ)
    (h : ∀ L ∈ SimplexSweep.leaves B₀ R₀ U, cost L ≤ (1+b^6) * n) :
    SimplexSweep.charged SimplexSweepGreedy.coefficient B₀ R₀ U +
    (∑ L ∈ SimplexSweep.leaves B₀ R₀ U, cost L) ≤ allMasks b n := by
  unfold allMasks
  rw [Nat.mul_add, Nat.mul_one]
  refine Nat.add_le_add (SimplexSweep.work_bound ..) ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (SimplexSweep.card_le_work ..)

theorem cell_bound (b : ℕ) : 1 + b^6 ≤ SimplexSweep.work b := by
  have h := (SimplexSweep.base_bounds b).2.1
  rw [Nat.add_comm]
  refine (h.trans (Nat.le_self_pow (by decide : 24 ≠ 0) _)).trans ?_
  exact Nat.le_mul_of_pos_left _ (by positivity : 0 < 100 + SimplexSweepGreedy.coefficient)

private theorem log_nat {x n w r : ℕ} (h : x + 1 ≤ (w+1)^r * (n+1)) :
    Real.log ((x:ℝ)+1) ≤ (r:ℝ) * Real.log ((w:ℝ)+1) + Real.log ((n:ℝ)+1) := by
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private theorem norm_log (x : ℕ) : ‖Real.log ((x:ℝ)+1)‖ = Real.log ((x:ℝ)+1) :=
  Real.norm_of_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))

private theorem log_dyadic (e w : ℕ) (hw : 0 < w) :
    ‖Real.log (((2^e:ℕ):ℝ)+1)‖ ≤ Real.log 2 * e + Real.log ((w:ℝ)+1) := by
  have one : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have wp : (1:ℝ) ≤ w := by exact_mod_cast hw
  rw [norm_log, mul_comm (Real.log 2), ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  push_cast
  exact Real.log_le_log (by positivity) (by nlinarith)

theorem log_allMasks (b n d : ℕ) :
    Real.log (((b^d * allMasks b n : ℕ):ℝ) + 1) ≤
      ((d+2:ℕ):ℝ) * Real.log ((SimplexSweep.work b:ℝ)+1) +
      Real.log ((n:ℝ)+1) := by
  let w := SimplexSweep.work b
  have hw : 1+b^6 ≤ w := cell_bound b
  have hb : b ≤ w := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans (by omega)
  have h : b^d * allMasks b n + 1 ≤ (w+1)^(d+2) * (n+1) := by
    have p : 1 ≤ (w+1)^d := Nat.one_le_pow d (w+1) (by omega)
    calc
      _ ≤ (w+1)^d * (w * (1 + w * n)) + (w+1)^d := by
        unfold allMasks
        change b^d * (w * (1 + (1 + b^6) * n)) + 1 ≤ _
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _))) p
      _ = (w+1)^d * (w * (1 + w * n) + 1) := by ring
      _ ≤ _ := by
        rw [pow_add, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by nlinarith)
  exact log_nat h

/-- Black-box version valid for any uniform bound on each query. -/
theorem multiply (N : ℕ → ℕ) (d : ℕ)
    (hn : (fun b => Real.log ((N b:ℝ)+1)) =o[atTop] (fun b => CSPRate.exponent (4*b^4))) :
    (fun b => Real.log (((b^d * allMasks b (N b) : ℕ):ℝ) + 1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) := by
  refine IsBigO.trans_isLittleO ?_ ((SimplexSweep.rate.const_mul_left ((d+2:ℕ):ℝ)).add hn)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  rw [norm_log]
  exact log_allMasks b (N b) d

theorem padded (C : ℕ) (hc : 64 ≤ C) :
    ∀ᶠ b : ℕ in atTop, M C (kOf b) b ≤ 9*b^4 := by
  filter_upwards [eventually_ge_atTop (2^16 : ℕ),
    kOf_tendsto.eventually_ge_atTop (C+3)] with b hb hk
  have hl : 16 ≤ b.log2 := (Nat.le_log2 (by omega)).mpr hb
  exact M_upper (log_bounds hl).1 (Large.volume (C := C) ⟨hc,hk⟩)

theorem query_rate (C : ℕ) (hc : 64 ≤ C) (b₀ : ℕ → ℕ)
    (h₀ : (fun b => (b₀ b:ℝ)) =o[atTop] (fun b => CSPRate.exponent (4*b^4))) :
    (fun b => Real.log (((2^SimplexRate.bits C (kOf b) (M C (kOf b) b) (b₀ b):ℕ):ℝ)+1))
      =o[atTop] (fun b => CSPRate.exponent (4*b^4)) := by
  have h := SimplexRate.closed_rate C (fun b => M C (kOf b) b) b₀ 9 (padded C hc) h₀
  refine IsBigO.trans_isLittleO ?_ ((h.const_mul_left (Real.log 2)).add SimplexSweep.rate)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  exact log_dyadic _ _ (SimplexSweep.work_pos b)

theorem polynomial_rate (C : ℕ) (hc : 64 ≤ C) (b₀ : ℕ → ℕ)
    (h₀ : (fun b => (b₀ b:ℝ)) =o[atTop] (fun b => CSPRate.exponent (4*b^4))) (d : ℕ) :
    (fun b => Real.log (((b^d * total C b (b₀ b) : ℕ):ℝ)+1))
      =o[atTop] (fun b => CSPRate.exponent (4*b^4)) :=
  multiply _ d (query_rate C hc b₀ h₀)

theorem rate (C : ℕ) (hc : 64 ≤ C) (b₀ : ℕ → ℕ)
    (h₀ : (fun b => (b₀ b:ℝ)) =o[atTop] (fun b => CSPRate.exponent (4*b^4))) :
    (fun b => Real.log ((total C b (b₀ b):ℝ)+1))
      =o[atTop] (fun b => CSPRate.exponent (4*b^4)) := by
  simpa only [pow_zero, one_mul] using polynomial_rate C hc b₀ h₀ 0

theorem of_le (C : ℕ) (hc : 64 ≤ C) (b₀ : ℕ → ℕ)
    (h₀ : (fun b => (b₀ b:ℝ)) =o[atTop] (fun b => CSPRate.exponent (4*b^4)))
    (d : ℕ) (cost : ℕ → ℕ) (bound : ∀ᶠ b in atTop, cost b ≤ b^d * total C b (b₀ b)) :
    (fun b => Real.log ((cost b:ℝ)+1)) =o[atTop] (fun b => CSPRate.exponent (4*b^4)) := by
  refine IsBigO.trans_isLittleO ?_ (polynomial_rate C hc b₀ h₀ d)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [bound] with b h
  rw [norm_log]
  exact Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)

end
end Sudoku.Frontier.SimplexRateFinal
