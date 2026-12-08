import Sudoku.OuterPreprocessingProgram

/-!
# A single uniform bit budget for the executing preprocessing machine

The parameter bank is computed from the binary universe-size word. Its
measured storage bound is substituted into the actual large-branch budget,
including every target, canonical-recovery query and greedy scan. This
eliminates the intermediate word-width parameter from the final bound.

The polynomial degree and coefficient are fixed. Its base records the
input lengths, the explicit small-target count and the computed schedule.
-/

namespace Sudoku.OuterPreprocessingBudget

open OAI.Algorithms.SubexponentialSAT
open BitProgram
open OuterPreprocessingPorts

def base (m N L LM LW : ℕ) : ℕ :=
  m + N + L + LM + LW + OuterLargeBranchBudget.B N +
    OuterLargeBranchBudget.ell N * ComputableContainerSchedule.degree N + 16

def coefficient : ℕ := 10 ^ 160 * (2 ^ 50) ^ 48 + 2 ^ 50

def budget (m N L LM LW : ℕ) : ℕ := coefficient * base m N L LM LW ^ 96

/-- The actual parameter-bank storage bound enlarges the common base by at
most a fixed multiple of its square. -/
theorem parameter_base_le (m N L LM LW : ℕ) :
    OuterLargeBranchBudget.base m N
        (L + ParameterPreparationProgram.timeBound N L) ≤
      2 ^ 50 * base m N L LM LW ^ 2 := by
  let Z := base m N L LM LW
  have hZ : 0 < Z := by dsimp [Z, base]; omega
  have h12 : Z ≤ Z ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 2)
  have hNL : N + L + 16 ≤ Z := by dsimp [Z, base]; omega
  have htime : ParameterPreparationProgram.timeBound N L ≤ 2 ^ 40 * Z ^ 2 :=
    (OuterParameterStage.parameter_time_polynomial N L).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNL 2))
  have hraw : OuterLargeBranchBudget.base m N
      (L + ParameterPreparationProgram.timeBound N L) ≤
        Z + ParameterPreparationProgram.timeBound N L := by
    dsimp [OuterLargeBranchBudget.base, Z, base]
    omega
  calc
    _ ≤ Z + ParameterPreparationProgram.timeBound N L := hraw
    _ ≤ (2 ^ 40 + 1) * Z ^ 2 := by omega
    _ ≤ 2 ^ 50 * Z ^ 2 := Nat.mul_le_mul_right _ (by norm_num)

theorem large_budget_le (m N L LM LW : ℕ) :
    OuterLargeBranch.sourceBudget m N (L + ParameterPreparationProgram.timeBound N L) ≤
      (10 ^ 160 * (2 ^ 50) ^ 48) * base m N L LM LW ^ 96 := by
  unfold OuterLargeBranch.sourceBudget OuterLargeBranchBudget.sourceBudget
  calc
    _ ≤ 10 ^ 160 * (2 ^ 50 * base m N L LM LW ^ 2) ^ 48 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (parameter_base_le m N L LM LW) 48)
    _ = (10 ^ 160 * (2 ^ 50) ^ 48) * base m N L LM LW ^ 96 := by
      rw [mul_pow, ← pow_mul (base m N L LM LW) 2 48]
      exact (Nat.mul_assoc _ _ _).symm

/-- Parsing, parameter computation, the fallback branch, and finite control
are bounded separately before being absorbed into the common polynomial. -/
theorem overhead_le (m N L LM LW : ℕ) :
    9 * (L + LM + LW) + 6 * m + 30 + OuterParameterStage.bound N L + 12 * m + 16 ≤
      2 ^ 50 * base m N L LM LW ^ 96 := by
  let Z := base m N L LM LW
  have hZ : 0 < Z := by dsimp [Z, base]; omega
  have h12 : Z ≤ Z ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 2)
  have h296 : Z ^ 2 ≤ Z ^ 96 := Nat.pow_le_pow_right hZ (by decide : 2 ≤ 96)
  have hNL : N + L + 16 ≤ Z := by dsimp [Z, base]; omega
  have hparameter : OuterParameterStage.bound N L ≤ 2 ^ 46 * Z ^ 2 :=
    (OuterParameterStage.bound_polynomial N L).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNL 2))
  have hlinear : 9 * (L + LM + LW) + 6 * m + 30 + 12 * m + 16 ≤ 64 * Z := by
    dsimp [Z, base]
    omega
  have hlinear2 := hlinear.trans (Nat.mul_le_mul_left 64 h12)
  have hsmall :
      9 * (L + LM + LW) + 6 * m + 30 + OuterParameterStage.bound N L + 12 * m + 16 ≤
        2 ^ 50 * Z ^ 2 := by
    calc
      _ ≤ (2 ^ 46 + 64) * Z ^ 2 := by omega
      _ ≤ 2 ^ 50 * Z ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  exact hsmall.trans (Nat.mul_le_mul_left _ h296)

/-- A fixed explicit polynomial bounds the complete source runtime. The
statement has no assumed execution or backend-runtime premise. -/
theorem sourceBudget_le (m N L LM LW : ℕ) :
    OuterPreprocessingProgram.sourceBudget m N L LM LW ≤ budget m N L LM LW := by
  have hl := large_budget_le m N L LM LW
  have ho := overhead_le m N L LM LW
  unfold OuterPreprocessingProgram.sourceBudget budget
  calc
    _ = (9 * (L + LM + LW) + 6 * m + 30 + OuterParameterStage.bound N L + 12 * m + 16) +
        OuterLargeBranch.sourceBudget m N (L + ParameterPreparationProgram.timeBound N L) := by
      omega
    _ ≤ 2 ^ 50 * base m N L LM LW ^ 96 +
        (10 ^ 160 * (2 ^ 50) ^ 48) * base m N L LM LW ^ 96 :=
      Nat.add_le_add ho hl
    _ = coefficient * base m N L LM LW ^ 96 := by
      unfold coefficient
      exact (Nat.add_comm _ _).trans (Nat.add_mul _ _ _).symm

variable {m N : ℕ}

/-- The polynomial controls the actual one fixed source program, uniformly
over every membership word of the original candidate length. -/
theorem source_uniform (edge : Fin m → Finset (Fin N))
    (size masks retained : Word)
    (hsize : BinaryArithmetic.toNat size = N) (hlen : retained.length = m)
    (hwidth : ∀ e, (edge e).card ≤ 4) :
    ∃ final : Data,
      OuterPreprocessingProgram.Result edge masks retained final ∧
      RunsIn OuterPreprocessingProgram.program
        (budget m N size.length masks.length (OuterPreprocessingProgram.weighted edge).length)
        (BitProgram.initial OuterPreprocessingProgram.program
          (OuterPreprocessingProgram.input size masks
            (OuterPreprocessingProgram.weighted edge) retained))
        (final.withPC none) := by
  obtain ⟨final, hf, hr⟩ := OuterPreprocessingProgram.source_correct edge size masks retained
    hsize hlen hwidth
  exact ⟨final, hf, hr.mono (sourceBudget_le _ _ _ _ _)⟩

/-- Primitive Boolean-tape execution has the same uniform bound, multiplied
by the compiler overhead of this single fixed program. -/
theorem primitive_uniform (edge : Fin m → Finset (Fin N))
    (size masks retained : Word)
    (hsize : BinaryArithmetic.toNat size = N) (hlen : retained.length = m)
    (hwidth : ∀ e, (edge e).card ≤ 4) :
    ∃ final : Data,
      OuterPreprocessingProgram.Result edge masks retained final ∧
      Computation.RunsIn (primitive OuterPreprocessingProgram.program).step
        (primitiveOverhead OuterPreprocessingProgram.program *
          budget m N size.length masks.length (OuterPreprocessingProgram.weighted edge).length)
        ((primitive OuterPreprocessingProgram.program).init
          (OuterPreprocessingProgram.input size masks
            (OuterPreprocessingProgram.weighted edge) retained))
        (primitiveCfg OuterPreprocessingProgram.program (final.withPC none)) := by
  obtain ⟨final, hf, hr⟩ := source_uniform edge size masks retained hsize hlen hwidth
  refine ⟨final, hf, ?_⟩
  simpa only [primitive_initial] using primitive_execution OuterPreprocessingProgram.program hr

end Sudoku.OuterPreprocessingBudget
