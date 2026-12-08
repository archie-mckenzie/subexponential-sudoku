import Sudoku.SparsifiedSudoku

/-!
# Analytic work bounds for the actual generated Sudoku formulas

The quantities in this file are computed from the finite formula family
produced by `SparsifiedSudoku.scheduledFormulas`. Its actual cardinality and
each formula's actual variable count satisfy the stated bounds uniformly
over every input board. Summing exponential SAT weights over this family
still has a logarithm sublinear in the number of Sudoku cells.

The weights describe the exponential part of a prospective SAT runtime.
No assertion about the primitive running time of preprocessing or solving
is made here, and no algorithm-cost premise is used in the counting proofs.
-/

namespace Sudoku.SparsifiedSudokuBudget

open Filter Asymptotics
open scoped Topology BigOperators
open SparsifiedSudoku SparsifierRuntime SparseSchedule

noncomputable section

private theorem universeSize_tendsto :
    Tendsto (fun b : ℕ => 4 * b ^ 4) atTop atTop := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  exact tendsto_atTop_mono (fun b => by omega) hp

/-- The strict container count absorbs the extra `1`, including boards for
which the generated formula family is empty. -/
theorem eventually_log_family_card_succ_le :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b,
      Real.log ((scheduledFormulas board).card + 1 : ℝ) ≤
        16 * ((4 * b ^ 4 : ℕ) : ℝ) * fingerprintRate (4 * b ^ 4) := by
  filter_upwards [universeSize_tendsto.eventually
      IntegerContainerSchedule.eventually_fingerprint_parameters,
    universeSize_tendsto.eventually
      IntegerContainerSchedule.eventually_fingerprint_log_le] with b hb hl board
  have hcard := formulas_card_lt board
    (IntegerContainerSchedule.fingerprintLimit (4 * b ^ 4)) hb.1 (by omega)
  have hs : (scheduledFormulas board).card + 1 ≤
      IntegerContainerSchedule.degree (4 * b ^ 4) ^
        IntegerContainerSchedule.fingerprintLimit (4 * b ^ 4) := by
    exact hcard
  have hlog : Real.log ((scheduledFormulas board).card + 1 : ℝ) ≤
      Real.log ((IntegerContainerSchedule.degree (4 * b ^ 4) ^
        IntegerContainerSchedule.fingerprintLimit (4 * b ^ 4) : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hs
  exact hlog.trans hl

/-- The same estimate without the extra `1` also holds. -/
theorem eventually_log_family_card_le :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b,
      Real.log ((scheduledFormulas board).card : ℝ) ≤
        16 * ((4 * b ^ 4 : ℕ) : ℝ) * fingerprintRate (4 * b ^ 4) := by
  filter_upwards [eventually_log_family_card_succ_le] with b hb board
  apply le_trans ?_ (hb board)
  by_cases hz : (scheduledFormulas board).card = 0
  · simp [hz]
  · apply Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
    linarith

/-- A positive analytic weight attached to the actual finite family. The
extra unit handles an empty family without an exceptional logarithm case. -/
def familySATMass {b : ℕ} (A : ℝ) (board : Board b) : ℝ :=
  1 + ∑ F ∈ scheduledFormulas board, Real.exp (A * satExponent F.1)

theorem one_le_familySATMass {b : ℕ} (A : ℝ) (board : Board b) :
    1 ≤ familySATMass A board := by
  unfold familySATMass
  have hsum : 0 ≤ ∑ F ∈ scheduledFormulas board, Real.exp (A * satExponent F.1) :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  linarith

private theorem composedRate_nonneg (n : ℕ) : 0 ≤ composedRate n := by
  have hL : 0 < logSize n := by
    apply Real.log_pos
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL.le _)

/-- Uniformly over every input board, summing the exponential weights uses
the actual branch count and actual variable counts. -/
theorem eventually_log_familySATMass_le (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b,
      Real.log (familySATMass A board) ≤
        16 * ((4 * b ^ 4 : ℕ) : ℝ) * fingerprintRate (4 * b ^ 4) +
        A * (644 * ((4 * b ^ 4 : ℕ) : ℝ) * composedRate (4 * b ^ 4)) := by
  filter_upwards [eventually_log_family_card_succ_le,
    eventually_scheduled_satExponent_le] with b hc he board
  let E : ℝ := 644 * ((4 * b ^ 4 : ℕ) : ℝ) * composedRate (4 * b ^ 4)
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (by positivity) (composedRate_nonneg _)
  have hexp : 1 ≤ Real.exp (A * E) := Real.one_le_exp_iff.mpr (mul_nonneg hA hE)
  have hsum : (∑ F ∈ scheduledFormulas board, Real.exp (A * satExponent F.1)) ≤
      (scheduledFormulas board).card * Real.exp (A * E) := by
    calc
      _ ≤ ∑ _F ∈ scheduledFormulas board, Real.exp (A * E) := by
        apply Finset.sum_le_sum
        intro F hF
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (he board F hF) hA)
      _ = _ := by simp
  have hmass : familySATMass A board ≤
      ((scheduledFormulas board).card + 1 : ℝ) * Real.exp (A * E) := by
    unfold familySATMass
    nlinarith
  have hpos : 0 < familySATMass A board := lt_of_lt_of_le zero_lt_one (one_le_familySATMass A board)
  calc
    Real.log (familySATMass A board) ≤
        Real.log (((scheduledFormulas board).card + 1 : ℝ) * Real.exp (A * E)) :=
      Real.log_le_log hpos hmass
    _ = Real.log ((scheduledFormulas board).card + 1 : ℝ) + A * E := by
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    _ ≤ _ := add_le_add (hc board) le_rfl

/-- The uniform exponent from the actual formula-family bounds is `o(b^4)`.
The final term allows any fixed polynomial search or encoding overhead. -/
theorem family_exponent_isLittleO_cells (A D : ℝ) :
    (fun b : ℕ => 16 * ((4 * b ^ 4 : ℕ) : ℝ) * fingerprintRate (4 * b ^ 4) +
      A * (644 * ((4 * b ^ 4 : ℕ) : ℝ) * composedRate (4 * b ^ 4)) +
      D * Real.log ((b : ℝ) + 1)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hbase : (fun n : ℕ => 16 * (n : ℝ) * fingerprintRate n +
      A * (644 * (n : ℝ) * composedRate n)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    simpa only [mul_assoc] using
      (fingerprint_exponent_isLittleO.const_mul_left 16).add
        ((composed_exponent_isLittleO.const_mul_left 644).const_mul_left A)
  have hc := hbase.comp_tendsto universeSize_tendsto
  have hsmall : (fun b : ℕ => 16 * ((4 * b ^ 4 : ℕ) : ℝ) * fingerprintRate (4 * b ^ 4) +
      A * (644 * ((4 * b ^ 4 : ℕ) : ℝ) * composedRate (4 * b ^ 4))) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    apply IsLittleO.of_const_mul_right (c := (4 : ℝ))
    simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  exact hsmall.add (log_succ_isLittleO_cells.const_mul_left D)

/-- For any family of input boards, the analytic SAT weight of the actual
generated formulas has a sublinear logarithm in the number of cells. -/
theorem generated_family_log_isLittleO_cells (A : ℝ) (hA : 0 ≤ A)
    (boards : (b : ℕ) → Board b) :
    (fun b => Real.log (familySATMass A (boards b))) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hO : (fun b => Real.log (familySATMass A (boards b))) =O[atTop]
      (fun b : ℕ => 16 * ((4 * b ^ 4 : ℕ) : ℝ) * fingerprintRate (4 * b ^ 4) +
        A * (644 * ((4 * b ^ 4 : ℕ) : ℝ) * composedRate (4 * b ^ 4))) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_log_familySATMass_le A hA] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (one_le_familySATMass A (boards b)))]
    exact hb (boards b)
  apply hO.trans_isLittleO
  simpa only [zero_mul, add_zero] using family_exponent_isLittleO_cells A 0

/-- In particular the number of formulas actually generated, independently
of any prospective SAT cost, is subexponential in the number of cells. -/
theorem generated_family_count_subexponential (boards : (b : ℕ) → Board b) :
    (fun b => Real.log ((scheduledFormulas (boards b)).card + 1 : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  simpa [familySATMass, add_comm] using
    generated_family_log_isLittleO_cells 0 (by norm_num) boards

/-- Polynomial work per branch or polynomially many decision searches
multiply the actual-family envelope by a fixed polynomial. -/
def familyEnvelope {b : ℕ} (A : ℝ) (D : ℕ) (board : Board b) : ℝ :=
  ((b : ℝ) + 1) ^ D * familySATMass A board

theorem log_familyEnvelope {b : ℕ} (A : ℝ) (D : ℕ) (board : Board b) :
    Real.log (familyEnvelope A D board) =
      (D : ℝ) * Real.log ((b : ℝ) + 1) + Real.log (familySATMass A board) := by
  unfold familyEnvelope
  have hpos : 0 < familySATMass A board := lt_of_lt_of_le zero_lt_one (one_le_familySATMass A board)
  rw [Real.log_mul (by positivity) (ne_of_gt hpos), Real.log_pow]

theorem generated_family_envelope_subexponential (A : ℝ) (hA : 0 ≤ A) (D : ℕ)
    (boards : (b : ℕ) → Board b) :
    (fun b => Real.log (familyEnvelope A D (boards b))) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  simpa only [log_familyEnvelope] using
    (log_succ_isLittleO_cells.const_mul_left (D : ℝ)).add
      (generated_family_log_isLittleO_cells A hA boards)

end

end Sudoku.SparsifiedSudokuBudget
