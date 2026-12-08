import Sudoku.SATFormulaBatchExecution
import Sudoku.SATBatchUniformRuntime
import Sudoku.FinitePrefixExecution

/-!
# All-size execution bounds for finite families of SAT batches

The input is the already serialized formula list. Formula generation and
serialization are separate measured components. Here the source SAT trace
contract, actual batch execution, eventual shape bounds, and finite-prefix
completion are connected without a proof-certificate input to the machine.
-/

namespace Sudoku.SATFamilyExecution

open OAI.Algorithms.SubexponentialSAT
open BitProgram SATBatchController SATBatchPrimitive
open UniformRecoveryRuntime Filter Asymptotics
open scoped Topology

abbrev Formula := SATFormulaBatchExecution.Formula

variable {r s l : ℕ}

def Shape (C A : ℝ) (d b : ℕ) (forms : List Formula) : Prop :=
  forms.length ≤ branchBound b ∧
  ∀ F ∈ forms,
    SATFormulaBatchExecution.formulaRuntime C A d F ≤ uniformBound C A d b ∧
    Encoding.formulaBitLength F.2 ≤ SATBatchUniformRuntime.inputBound b

theorem uniform_runs (p : Program r s l) (C A : ℝ) (d b : ℕ)
    (hsource : SATFormulaBatchExecution.SourceContract p C A d)
    (forms : List Formula) (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2)
    (hshape : Shape C A d b forms) :
    ∃ runs : List (Run p),
      words runs = forms.map (fun F => Encoding.encodeCNF F.2) ∧
      resultBit runs = SATFormulaBatchExecution.result forms ∧
      (∀ run ∈ runs, (run.steps : ℝ) ≤ uniformBound C A d b) ∧
      (∀ run ∈ runs, run.word.length ≤ SATBatchUniformRuntime.inputBound b) ∧
      runs.length ≤ branchBound b := by
  obtain ⟨runs, hw, hr, hl, _, hf⟩ :=
    SATFormulaBatchExecution.runs_exist p C A d hsource forms hwidth
  refine ⟨runs, hw, hr, ?_, ?_, hl.le.trans hshape.1⟩
  · intro run hrun
    obtain ⟨F, hF, _, _, ht⟩ := hf run hrun
    exact ht.trans (hshape.2 F hF).1
  · intro run hrun
    obtain ⟨F, hF, hw, _, _⟩ := hf run hrun
    rw [hw]
    exact (hshape.2 F hF).2

theorem source_trace_uniform (p : Program r s l) (C A : ℝ) (d b : ℕ)
    (hsource : SATFormulaBatchExecution.SourceContract p C A d)
    (forms : List Formula) (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2)
    (hshape : Shape C A d b forms) :
    ∃ t : ℕ, ∃ final : Data r s,
      Trace (program p) t (initial (program p) (SATFormulaBatchExecution.input forms))
        (final.withPC none) ∧
      t ≤ SATBatchUniformRuntime.runtime p C A d b ∧
      final.stacks (answer s) = [SATFormulaBatchExecution.result forms] := by
  obtain ⟨runs, hw, hr, ht, hl, hc⟩ := uniform_runs p C A d b hsource forms hwidth hshape
  obtain ⟨t, final, htrace, htime, hanswer⟩ := program_trace p runs
  have ht' : ∀ run ∈ runs, run.steps ≤ Nat.ceil (uniformBound C A d b) := by
    intro run hrun
    exact_mod_cast (ht run hrun).trans (Nat.le_ceil _)
  have hbudget := (budget_le p runs _ _ ht' hl).trans (Nat.mul_le_mul_left _ hc)
  have hpaid := Nat.add_le_add_right hbudget 9
  have hcompile :
      (3 * Nat.ceil (uniformBound C A d b) +
        9 * SATBatchUniformRuntime.inputBound b + 3 * s + r + 20) * branchBound b + 9 ≤
        SATBatchUniformRuntime.runtime p C A d b := by
    unfold SATBatchUniformRuntime.runtime
    exact Nat.le_mul_of_pos_left _ (overhead_pos p)
  refine ⟨t, final, ?_, htime.trans (hpaid.trans hcompile), ?_⟩
  · simpa only [SATFormulaBatchExecution.input, hw] using htrace
  · simpa only [hr] using hanswer

theorem primitive_uniform (p : Program r s l) (C A : ℝ) (d b : ℕ)
    (hsource : SATFormulaBatchExecution.SourceContract p C A d)
    (forms : List Formula) (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2)
    (hshape : Shape C A d b forms) :
    (machine p).OutputsInTime (SATFormulaBatchExecution.input forms)
      (SATFormulaBatchExecution.result forms) (SATBatchUniformRuntime.runtime p C A d b) := by
  obtain ⟨runs, hw, hr, ht, hl, hc⟩ := uniform_runs p C A d b hsource forms hwidth hshape
  have h := SATBatchUniformRuntime.outputsInTime p C A d b runs ht hl hc
  simpa only [SATFormulaBatchExecution.input, hw, hr] using h

universe u
variable {α : ℕ → Type u} [∀ b, Fintype (α b)]

/-- Total source SAT traces cover every finite prefix. Shape bounds are
required only eventually, uniformly over each finite input family. -/
theorem source_all_sizes (p : Program r s l) (C A : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hsource : SATFormulaBatchExecution.SourceContract p C A d)
    (forms : ∀ b, α b → List Formula)
    (hwidth : ∀ b x F, F ∈ forms b x → SAT.WidthAtMost 3 F.2)
    (hshape : ∀ᶠ b in atTop, ∀ x, Shape C A d b (forms b x)) :
    ∃ time : ℕ → ℕ,
      (∀ b, 0 < time b) ∧
      (∀ b x, ∃ t : ℕ, ∃ final : Data r s,
        Trace (program p) t
          (initial (program p) (SATFormulaBatchExecution.input (forms b x)))
          (final.withPC none) ∧ t ≤ time b ∧
          (final.stacks (answer s)).head? = some (SATFormulaBatchExecution.result (forms b x))) ∧
      time =ᶠ[atTop] SATBatchUniformRuntime.runtime p C A d ∧
      (fun b => Real.log (time b : ℝ)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  apply FinitePrefixExecution.source_completion (program p)
    (fun b x => SATFormulaBatchExecution.input (forms b x))
    (fun b x => SATFormulaBatchExecution.result (forms b x))
    ?_ (SATBatchUniformRuntime.runtime p C A d)
    (SATBatchUniformRuntime.runtime_pos p C A d) ?_
    (SATBatchUniformRuntime.runtime_subexponential p C A hC hA d)
  · intro b x
    obtain ⟨t, final, ht, _, ha⟩ :=
      SATFormulaBatchExecution.source_trace p C A d hsource (forms b x) (hwidth b x)
    refine ⟨t, final, ht, ?_⟩
    change (final.stacks (answer s)).head? = _
    rw [ha]
    rfl
  · filter_upwards [hshape] with b hb
    intro x
    obtain ⟨t, final, ht, hn, ha⟩ :=
      source_trace_uniform p C A d b hsource (forms b x) (hwidth b x) (hb x)
    refine ⟨t, final, ht, hn, ?_⟩
    change (final.stacks (answer s)).head? = _
    rw [ha]
    rfl

/-- One actual primitive machine has a uniform all-size subexponential
runtime on every encoded formula family, including its exceptional prefix. -/
theorem primitive_all_sizes (p : Program r s l) (C A : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hsource : SATFormulaBatchExecution.SourceContract p C A d)
    (forms : ∀ b, α b → List Formula)
    (hwidth : ∀ b x F, F ∈ forms b x → SAT.WidthAtMost 3 F.2)
    (hshape : ∀ᶠ b in atTop, ∀ x, Shape C A d b (forms b x)) :
    ∃ time : ℕ → ℕ,
      (∀ b, 0 < time b) ∧
      (∀ b x, (machine p).OutputsInTime (SATFormulaBatchExecution.input (forms b x))
        (SATFormulaBatchExecution.result (forms b x)) (time b)) ∧
      time =ᶠ[atTop] SATBatchUniformRuntime.runtime p C A d ∧
      (fun b => Real.log (time b : ℝ)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  apply FinitePrefixExecution.primitive_completion (machine p)
    (fun b x => SATFormulaBatchExecution.input (forms b x))
    (fun b x => SATFormulaBatchExecution.result (forms b x))
    ?_ (SATBatchUniformRuntime.runtime p C A d)
    (SATBatchUniformRuntime.runtime_pos p C A d) ?_
    (SATBatchUniformRuntime.runtime_subexponential p C A hC hA d)
  · intro b x
    obtain ⟨final, ⟨t, _, ht⟩, ha⟩ :=
      SATFormulaBatchExecution.outputsInTime p C A d hsource (forms b x) (hwidth b x)
    exact ⟨t, final, ht, ha⟩
  · filter_upwards [hshape] with b hb
    intro x
    exact primitive_uniform p C A d b hsource (forms b x) (hwidth b x) (hb x)

end Sudoku.SATFamilyExecution
