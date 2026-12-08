import Sudoku.SATBatchPrimitive
import OAI.Algorithms.SubexponentialSAT.SqrtLog.StatementScale

/-!
# Executing a formula list with one fixed SAT source program

The source contract requires genuine halting instruction traces. The batch
controller and primitive execution are then derived, with every duplicate
formula charged. The proof-only `Run` certificates are never machine input.
-/

namespace Sudoku.SATFormulaBatchExecution

open OAI.Algorithms.SubexponentialSAT
open BitProgram SATBatchController SATBatchPrimitive

abbrev Formula := Σ n : ℕ, SAT.CNF (Fin n)

def formulaAnswer (F : Formula) : Bool := decide (0 < SAT.count F.2)

theorem formulaAnswer_eq_true (F : Formula) :
    formulaAnswer F = true ↔ SAT.Satisfiable F.2 := by
  simpa only [formulaAnswer, decide_eq_true_eq] using SAT.count_pos_iff F.2

def input (forms : List Formula) : List Bool :=
  wireWords (forms.map (fun F => Encoding.encodeCNF F.2))

def result (forms : List Formula) : Bool := forms.any formulaAnswer

noncomputable def formulaRuntime (C A : ℝ) (d : ℕ) (F : Formula) : ℝ :=
  SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1

noncomputable def formulaTime (C A : ℝ) (d : ℕ) (F : Formula) : ℕ :=
  Nat.ceil (formulaRuntime C A d F)

variable {r s l : ℕ}

/-- The exact interface exported by the executing width-three SAT program. -/
def SourceContract (p : Program r s l) (C A : ℝ) (d : ℕ) : Prop :=
  ∀ F : Formula, SAT.WidthAtMost 3 F.2 →
    ∃ t : ℕ, ∃ final : StructuredProgram.State r s,
      Trace p t (initial p (Encoding.encodeCNF F.2)) (final.withPC none) ∧
      (final.stacks p.outputStack).head? = some (formulaAnswer F) ∧
      (t : ℝ) ≤ formulaRuntime C A d F

noncomputable def sourceBound (C A : ℝ) (d : ℕ) (r s : ℕ)
    (forms : List Formula) : ℕ :=
  3 * (forms.map (formulaTime C A d)).sum +
  9 * (forms.map (fun F => Encoding.formulaBitLength F.2)).sum +
  (3 * s + r + 20) * forms.length + 9

/-- The witnesses retain their source formula, including repeated formulas. -/
theorem runs_exist (p : Program r s l) (C A : ℝ) (d : ℕ)
    (hsource : SourceContract p C A d) (forms : List Formula)
    (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2) :
    ∃ runs : List (Run p),
      words runs = forms.map (fun F => Encoding.encodeCNF F.2) ∧
      resultBit runs = result forms ∧
      runs.length = forms.length ∧
      (runs.map Run.steps).sum ≤ (forms.map (formulaTime C A d)).sum ∧
      ∀ run ∈ runs, ∃ F ∈ forms,
        run.word = Encoding.encodeCNF F.2 ∧ run.bit = formulaAnswer F ∧
          (run.steps : ℝ) ≤ formulaRuntime C A d F := by
  revert hwidth
  induction forms with
  | nil => intro _; exact ⟨[], rfl, rfl, rfl, le_rfl, by simp⟩
  | cons F forms ih =>
    intro hwidth
    obtain ⟨t, final, ht, ha, hb⟩ := hsource F (hwidth F (by simp))
    let run : Run p := ⟨Encoding.encodeCNF F.2, formulaAnswer F, t, final, ht, ha⟩
    obtain ⟨runs, hw, hr, hl, hs, hf⟩ := ih (fun G hG => hwidth G (by simp [hG]))
    have hcap : t ≤ formulaTime C A d F := by
      exact_mod_cast hb.trans (Nat.le_ceil (formulaRuntime C A d F))
    refine ⟨run :: runs, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [words_cons, List.map_cons, run] using
        congrArg (List.cons (Encoding.encodeCNF F.2)) hw
    · simpa only [resultBit_cons, result, List.any_cons, run] using
        congrArg (Bool.or (formulaAnswer F)) hr
    · simp only [List.length_cons, hl]
    · simpa only [List.map_cons, List.sum_cons, run] using Nat.add_le_add hcap hs
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        exact ⟨F, by simp, rfl, rfl, hb⟩
      · obtain ⟨G, hG, hw, hb, ht⟩ := hf x hx
        exact ⟨G, List.mem_cons_of_mem _ hG, hw, hb, ht⟩

theorem source_trace (p : Program r s l) (C A : ℝ) (d : ℕ)
    (hsource : SourceContract p C A d) (forms : List Formula)
    (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2) :
    ∃ t : ℕ, ∃ final : Data r s,
      Trace (program p) t (initial (program p) (input forms)) (final.withPC none) ∧
      t ≤ sourceBound C A d r s forms ∧
      final.stacks (answer s) = [result forms] := by
  obtain ⟨runs, hw, hr, hl, hs, _⟩ := runs_exist p C A d hsource forms hwidth
  obtain ⟨t, final, ht, hb, ha⟩ := program_trace p runs
  have hlength : (runs.map (fun run => run.word.length)).sum =
      (forms.map (fun F => Encoding.formulaBitLength F.2)).sum := by
    have h := congrArg (fun ws : List (List Bool) => (ws.map List.length).sum) hw
    simpa only [words, List.map_map, Function.comp_def, Encoding.formulaBitLength] using h
  have hbudget : budget runs + 9 ≤ sourceBound C A d r s forms := by
    rw [SATBatchPrimitive.budget_eq p runs, hlength, hl]
    unfold sourceBound
    omega
  refine ⟨t, final, ?_, hb.trans hbudget, ?_⟩
  · simpa only [input, hw] using ht
  · simpa only [hr] using ha

/-- Actual primitive execution on the serialized formula list. -/
theorem outputsInTime (p : Program r s l) (C A : ℝ) (d : ℕ)
    (hsource : SourceContract p C A d) (forms : List Formula)
    (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2) :
    (machine p).OutputsInTime (input forms) (result forms)
      (overhead p * sourceBound C A d r s forms) := by
  obtain ⟨t, final, ht, hb, ha⟩ := source_trace p C A d hsource forms hwidth
  apply primitive_outputs_of_halted (program p) ⟨t, hb, ht⟩ rfl
  change (final.stacks (answer s)).head? = some (result forms)
  rw [ha]
  rfl

theorem result_eq_true (forms : List Formula) :
    result forms = true ↔ ∃ F ∈ forms, SAT.Satisfiable F.2 := by
  simp only [result, List.any_eq_true, formulaAnswer_eq_true]

end Sudoku.SATFormulaBatchExecution
