import Sudoku.RecoveryProgramPrimitive
import Sudoku.RecoveryProgramRuntime

/-!
# Uniform bounds for the executing recovery machine

The same primitive program handles every board size, immutable context, and
retained mask. The two external bounds below concern actual decision traces
and physical context bits. All recovery control and copying is then measured
by the machine theorem, and its logarithmic asymptotic follows separately.
-/

namespace Sudoku.RecoveryProgramUniform

open OAI.Algorithms.SubexponentialSAT
open BitProgram RecoveryProgram RecoveryProgramEntry
open Filter Asymptotics

variable {r s l : ℕ}

/-- The bound is uniform over every input context and original membership
mask satisfying the stated representation bounds. It includes all adaptive
queries of the recovery loop, with no oracle-cost substitution. -/
theorem word_execution (p : Program r s l) (T L : ℕ → ℕ) (b : ℕ)
    (ctx mask : List Bool) (backend : List Bool → Bool)
    (hm : mask.length ≤ b ^ 6) (hL : ctx.length ≤ L b)
    (hsource : SourceContract p ctx backend mask.length (T b)) :
    ∃ c : (RecoveryProgramPrimitive.machine p).Cfg,
      Computation.RunsIn (RecoveryProgramPrimitive.machine p).step
        (RecoveryProgramRuntime.runtime 7 s r T L b)
        ((RecoveryProgramPrimitive.machine p).init (inputWord ctx mask)) c ∧
      c.state = .inl (backend mask) ∧
      c.tapes (output s) =
        Turing.Tape.mk₁ ((RecoveryProgramSemantics.outputWire backend mask).map some) := by
  obtain ⟨c, hc, hs, ho⟩ := RecoveryProgramPrimitive.word_execution
    p ctx mask backend (T b) hsource
  refine ⟨c, hc.mono ?_, hs, ho⟩
  exact RecoveryProgramRuntime.sourceBound_le_runtime 7 s r T L b
    mask.length (T b) ctx.length hm le_rfl hL

/-- A fixed primitive recovery machine and a single subexponential runtime
bound for every size-`b` query context. The source contract must be discharged
by the executing preprocessing, serialization, and SAT decision program. -/
theorem fixed_subexponential_machine (p : Program r s l) (T L : ℕ → ℕ)
    (hT : RecoveryProgramRuntime.LogSubexponential T)
    (hL : RecoveryProgramRuntime.LogSubexponential L) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      (fun b => Real.log ((R b : ℝ) + 1)) =o[atTop]
        (fun b : ℕ => (b : ℝ) ^ 4) ∧
      ∀ (b : ℕ) (ctx mask : List Bool) (backend : List Bool → Bool),
        mask.length ≤ b ^ 6 → ctx.length ≤ L b →
        SourceContract p ctx backend mask.length (T b) →
        ∃ c : M.Cfg,
          Computation.RunsIn M.step (R b) (M.init (inputWord ctx mask)) c ∧
          c.state = .inl (backend mask) ∧
          c.tapes out =
            Turing.Tape.mk₁ ((RecoveryProgramSemantics.outputWire backend mask).map some) := by
  refine ⟨RecoveryProgramPrimitive.machine p, output s,
    RecoveryProgramRuntime.runtime 7 s r T L,
    RecoveryProgramRuntime.runtime_subexponential 7 s r T L hT hL, ?_⟩
  exact word_execution p T L

end Sudoku.RecoveryProgramUniform
