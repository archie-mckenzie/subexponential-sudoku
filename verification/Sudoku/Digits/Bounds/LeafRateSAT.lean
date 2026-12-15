import Sudoku.SATSourceExecution
import Sudoku.SATRuntimeEnvelope
import OAI.Algorithms.SubexponentialSAT.QuantitativeSparsify

/-!
# Fixed-width SAT leaves with dense conflict clauses

The two-digit encoding can produce quadratically many conflicts. Every
width-four CNF on `n` variables nevertheless has polynomial serialized
length. The fixed source machine below therefore pays a polynomial factor
in `n` times the pinned SAT exponential, uniformly over all such formulas.
-/

namespace Sudoku.Frontier.LeafRateSAT

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

/-- Counting distinct bounded-width clauses covers any density, including
clauses with both polarities of a variable and the empty clause. -/
theorem formula_bits_poly {n k : ℕ} (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost k F) :
    Encoding.formulaBitLength F + 1 ≤
      (3 + (4 + 8 * k) * 2 ^ k) * (n + 1) ^ (k + 1) := by
  have hcl := QuantitativeSparsify.clause_count_le F k hw
  have hbits := Encoding.formulaBitLength_upper F hw
  have hp : (2 * n + 1) ^ k ≤ (2 * (n + 1)) ^ k :=
    Nat.pow_le_pow_left (by omega) _
  have hcoeff : 4 + (8 * n + 8) * k ≤ (4 + 8 * k) * (n + 1) := by nlinarith
  have hprod := Nat.mul_le_mul hcoeff (hcl.trans hp)
  have hbase : n + 1 ≤ (n + 1) ^ (k + 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := n + 1) (by omega)
      (show 1 ≤ k + 1 by omega)
  rw [mul_pow] at hprod
  rw [pow_succ] at hbase ⊢
  nlinarith

def SourceBound (k : ℕ) : Prop :=
    ∃ (labels : ℕ) (p : Program 80 1220 labels) (C A : ℝ) (d : ℕ),
      0 < C ∧ 0 < A ∧ 0 < d ∧
      ∀ (n : ℕ) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
        ∃ (time : ℕ) (final : StructuredProgram.State 80 1220),
          Trace p time (initial p (Encoding.encodeCNF F)) (final.withPC none) ∧
          final.stacks p.outputStack = [decide (0 < SAT.count F)] ∧
          (decide (0 < SAT.count F) = true ↔ SAT.Satisfiable F) ∧
          (time : ℝ) ≤ C * ((n : ℝ) + 1) ^ d *
            Real.exp (A * SparsifierRuntime.satExponent n)

/-- The source trace and its polynomial-in-variables cost at any fixed
width. The constants precede the formula and its number of variables. -/
theorem source_fixed (k : ℕ) (hk : 2 ≤ k) : SourceBound k := by
  obtain ⟨labels, p, C, A, d, _, hC, hA, hd, run⟩ :=
    SATSourceExecution.source_count_and_sat k hk
  let K := 3 + (4 + 8 * k) * 2 ^ k
  refine ⟨labels, p, C * (K : ℝ) ^ d, A * Real.log 2, (k + 1) * d,
    mul_pos hC (pow_pos (by dsimp [K]; positivity) _),
    mul_pos hA (Real.log_pos (by norm_num)), Nat.mul_pos (by omega) hd, ?_⟩
  intro n F hw
  obtain ⟨time, final, ht, hout, hcorrect, htime⟩ := run n F hw
  refine ⟨time, final, ht, hout, hcorrect, htime.trans ?_⟩
  have hL : (Encoding.formulaBitLength F : ℝ) + 1 ≤
      (K : ℝ) * ((n : ℝ) + 1) ^ (k + 1) := by
    exact_mod_cast formula_bits_poly F hw
  have hpow := pow_le_pow_left₀ (by positivity) hL d
  have hexp : (2 : ℝ) ^ (A * SqrtLog.Statement.runtimeScale n) =
      Real.exp ((A * Real.log 2) * SparsifierRuntime.satExponent n) := by
    rw [SATRuntimeEnvelope.runtimeScale_eq_satExponent, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  unfold SqrtLog.Statement.runtimeBound
  rw [hexp]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  rw [mul_pow, ← pow_mul] at hpow
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow hC.le

/-- A single source instruction table suffices for the width-four two-digit
Sudoku leaf encoding. -/
theorem source_four : SourceBound 4 := source_fixed 4 (by decide)

def PrimitiveBound (k : ℕ) : Prop :=
    ∃ (M : Computation.PrimitiveMachine) (C A : ℝ) (d : ℕ),
      0 < C ∧ 0 < A ∧ 0 < d ∧
      ∀ (n : ℕ) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
        ∃ (time : ℕ) (answer : Bool),
          M.OutputsInTime (Encoding.encodeCNF F) answer time ∧
          (answer = true ↔ SAT.Satisfiable F) ∧
          (time : ℝ) ≤ C * ((n : ℝ) + 1) ^ d *
            Real.exp (A * SparsifierRuntime.satExponent n)

/-- Primitive simulation has a constant overhead for each fixed width. -/
theorem primitive_fixed (k : ℕ) (hk : 2 ≤ k) : PrimitiveBound k := by
  obtain ⟨_, p, C, A, d, hC, hA, hd, run⟩ := source_fixed k hk
  refine ⟨primitive p, (primitiveOverhead p : ℝ) * C, A, d,
    mul_pos (Nat.cast_pos.mpr (primitiveOverhead_pos p)) hC, hA, hd, ?_⟩
  intro n F hw
  obtain ⟨t, final, htrace, houtput, hcorrect, ht⟩ := run n F hw
  refine ⟨primitiveOverhead p * t, _, primitive_outputs_of_halted p
    ⟨t, le_rfl, htrace⟩ rfl ?_, hcorrect, ?_⟩
  · change (final.stacks p.outputStack).head? = _
    rw [houtput]
    rfl
  · push_cast
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht
      (Nat.cast_nonneg (α := ℝ) (primitiveOverhead p))

/-- One fixed primitive SAT machine for the two-digit Sudoku leaves. -/
theorem primitive_four : PrimitiveBound 4 := primitive_fixed 4 (by decide)

end Sudoku.Frontier.LeafRateSAT
