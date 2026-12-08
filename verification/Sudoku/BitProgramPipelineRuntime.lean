import Sudoku.BitProgramPipeline
import Sudoku.RecoveryProgramRuntime

/-! Uniform bounds for the physically executed two-program pipeline. -/

namespace Sudoku.BitProgramPipelineRuntime

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BitProgramPipeline RecoveryProgramRuntime
open Filter Asymptotics

/-- Positive total runtime bounds from finite-prefix completion can be used
with the zero-safe logarithmic closure lemmas. -/
theorem logSubexponential_of_log (f : ℕ → ℕ)
    (hpos : ∀ᶠ b in atTop, 0 < f b)
    (hf : (fun b => Real.log (f b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4)) : LogSubexponential f := by
  have hs := hf.add (LogSubexponential.const 1)
  apply IsBigO.trans_isLittleO _ hs
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hpos] with b hb
  have hp : (0 : ℝ) < f b := Nat.cast_pos.mpr hb
  have hone : (1 : ℝ) ≤ f b := Nat.one_le_cast.mpr (Nat.one_le_of_lt hb)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
  simp only [Nat.cast_one]
  calc
    Real.log ((f b : ℝ) + 1) ≤ Real.log ((f b : ℝ) * 2) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log (f b : ℝ) + Real.log ((1 : ℝ) + 1) := by
      rw [Real.log_mul hp.ne' (by norm_num)]
      norm_num

variable {r₁ s₁ l₁ r₂ s₂ l₂ : ℕ}

def runtime (r s : ℕ) (P Q I : ℕ → ℕ) (b : ℕ) : ℕ :=
  7 * (10 * P b + 9 * I b + 3 * s + r + Q b + 6)

theorem runtime_subexponential (r s : ℕ) (P Q I : ℕ → ℕ)
    (hP : LogSubexponential P) (hQ : LogSubexponential Q) (hI : LogSubexponential I) :
    LogSubexponential (runtime r s P Q I) := by
  have hc := LogSubexponential.const
  exact (hc 7).mul ((((((hc 10).mul hP).add ((hc 9).mul hI)).add
    (hc (3 * s))).add (hc r)).add hQ |>.add (hc 6))

/-- Uniformity covers all physical inputs meeting the size and source-trace
bounds. The two finite instruction tables have no dependency on that input. -/
theorem word_execution (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂)
    (P Q I : ℕ → ℕ) (b : ℕ) (input middle : List Bool)
    (firstTime secondTime : ℕ) (first : State r₁ s₁) (second : State r₂ s₂)
    (hfirst : Trace p firstTime (initial p input) (first.withPC none))
    (hword : first.stacks p.outputStack = middle)
    (hsecond : Trace q secondTime (initial q middle) (second.withPC none))
    (hP : firstTime ≤ P b) (hQ : secondTime ≤ Q b) (hI : input.length ≤ I b) :
    ∃ c : (machine p q).Cfg,
      Computation.RunsIn (machine p q).step (runtime r₁ s₁ P Q I b)
        ((machine p q).init input) c ∧
      c.state = .inl ((second.stacks q.outputStack).head?.getD false) ∧
      c.tapes (program p q).outputStack =
        Turing.Tape.mk₁ ((second.stacks q.outputStack).map some) := by
  obtain ⟨c, hc, hs, ho⟩ := primitive_word_execution p q input middle
    firstTime secondTime first second hfirst hword hsecond
  refine ⟨c, hc.mono ?_, hs, ho⟩
  unfold sourceBound runtime
  omega

end Sudoku.BitProgramPipelineRuntime
