import Sudoku.GreedyRoundActivePhase

/-!
The score phase executes a preserving candidate-table copy, the concrete
degree-table program, and physical workspace erasure. Its bound counts the
live bits that cleanup may need to erase; no workspace is reset for free.
-/

namespace Sudoku.GreedyRoundScorePhase

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyRoundProgram GreedyRoundActivePhase
open scoped BigOperators

def prepared (a : GreedyRoundProgram.Data) : GreedyRoundProgram.Data :=
  afterCopy a Port.vertices 7 0 1

def source (a : GreedyRoundProgram.Data) : GreedyDegreeTableProgram.Data :=
  GreedyRoundFrame.project (registers (by decide)) degreeStacks a

def input {m : ℕ} (rows : List (Finset (Fin m))) (vertices : List (Fin m)) :
    GreedyDegreeTableProgram.Data :=
  GreedyDegreeTableProgram.data false false false false false false [] [] []
    (familyWire rows) (GreedySelectVertexProgram.vertexWire vertices) []

def output {m : ℕ} (rows : List (Finset (Fin m))) (vertices : List (Fin m)) :
    GreedyDegreeTableProgram.Data :=
  GreedyDegreeTableProgram.data false false false false true false [] [] []
    (familyWire rows) [] (GreedyContainerProgram.preparedInput rows.toFinset vertices)

def tableBudget (m rowCount vertexCount : ℕ) : ℕ :=
  23 + vertexCount * (rowCount * (35 * m + 61) + 8 * m + 53)

def budget (m rowCount vertexCount vertexBits liveBits : ℕ) : ℕ :=
  7 * vertexBits + 5 + GreedyRoundFrame.invokeBudget
    (tableBudget m rowCount vertexCount) (11 * (liveBits + vertexBits)) 16 10

theorem prepared_high (a : GreedyRoundProgram.Data) (j : Fin 64)
    (hj : 16 ≤ j.val) : (prepared a).stacks j = a.stacks j := by
  have h7 : j ≠ 7 := by intro h; subst j; simp at hj
  simp [prepared, afterCopy, StackRoutines.copyStacks, h7]

theorem source_bits_le (a : GreedyRoundProgram.Data) :
    stackBits (source a).stacks ≤ 10 * stackBits a.stacks := by
  calc
    stackBits (source a).stacks ≤ ∑ _i : Fin 10, stackBits a.stacks := by
      apply Finset.sum_le_sum
      intro i _
      exact GreedyRoundFrame.stack_length_le a.stacks (degreeStacks i)
    _ = 10 * stackBits a.stacks := by simp

theorem degreeStacks_range (i : Fin 10) :
    (degreeStacks i).val < 16 ∨ degreeStacks i = Port.pool ∨
      degreeStacks i = Port.scores := by
  fin_cases i <;> decide

theorem source_input {m : ℕ} (rows : List (Finset (Fin m)))
    (vertices : List (Fin m)) (a : GreedyRoundProgram.Data)
    (hp : a.stacks Port.pool = familyWire rows)
    (hv : a.stacks Port.vertices = GreedySelectVertexProgram.vertexWire vertices)
    (hs : a.stacks Port.scores = [])
    (hw : ∀ j ∈ workStacks, a.stacks j = [])
    (hr : ∀ j ∈ workRegisters, a.regs j = false) :
    source (prepared a) = input rows vertices := by
  apply state_ext
  · funext i
    fin_cases i <;>
      simp [source, GreedyRoundFrame.project, prepared, afterCopy, readRegs,
        registers, input, GreedyDegreeTableProgram.data,
        hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
        hr 4 (by decide), hr 5 (by decide)]
  · funext i
    fin_cases i <;>
      simp [source, GreedyRoundFrame.project, prepared, afterCopy,
        StackRoutines.copyStacks, degreeStacks, input, GreedyDegreeTableProgram.data,
        hp, hv, hs, hw 0 (by decide), hw 1 (by decide), hw 2 (by decide),
        hw 3 (by decide), hw 4 (by decide), hw 5 (by decide), hw 7 (by decide),
        hw 9 (by decide),
        show Port.pool ≠ (7 : Fin 64) from by decide,
        show Port.scores ≠ (7 : Fin 64) from by decide]

/-- A complete execution of the score phase from its actual caller state.
The pool and candidate masters survive; the exact score table is materialized
at port 59, with the fixed workspace and registers cleared for the selector. -/
theorem buildScores_eval {m : ℕ} (rows : List (Finset (Fin m))) (hn : rows.Nodup)
    (vertices : List (Fin m)) (a : GreedyRoundProgram.Data)
    (hp : a.stacks Port.pool = familyWire rows)
    (hv : a.stacks Port.vertices = GreedySelectVertexProgram.vertexWire vertices)
    (hs : a.stacks Port.scores = [])
    (hw : ∀ j ∈ workStacks, a.stacks j = [])
    (hr : ∀ j ∈ workRegisters, a.regs j = false)
    (htmp : a.stacks Port.copyScratch = []) :
    ∃ t b, t ≤ budget m rows.length vertices.length
        (GreedySelectVertexProgram.vertexWire vertices).length (stackBits a.stacks) ∧
      Eval buildScores t a b ∧
      b.stacks Port.scores = GreedyContainerProgram.preparedInput rows.toFinset vertices ∧
      (∀ j : Fin 64, 16 ≤ j.val → j ≠ Port.scores → b.stacks j = a.stacks j) ∧
      (∀ j ∈ workStacks, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  let a₁ := prepared a
  have hcopy : Eval (copy Port.vertices 7)
      (7 * (GreedySelectVertexProgram.vertexWire vertices).length + 5) a a₁ := by
    simpa only [a₁, prepared, hv] using GreedyRoundProgram.copy_eval Port.vertices 7 a
      (by decide) (by decide) (by decide) htmp
  have hinput : source a₁ = input rows vertices := source_input rows vertices a hp hv hs hw hr
  obtain ⟨n, hnBound, hnTrace⟩ := GreedyDegreeTableProgram.program_degrees_runs rows hn vertices []
  simp only [List.append_nil] at hnTrace
  change Trace GreedyDegreeTableProgram.program n
    ((input rows vertices).withPC (some GreedyDegreeTableProgram.program.entry))
    ((output rows vertices).withPC none) at hnTrace
  rw [← hinput] at hnTrace
  obtain ⟨u, hu, hrun⟩ := GreedyRoundFrame.invoke_eval_bounded
    GreedyDegreeTableProgram.program (registers (by decide)) degreeStacks 0 1
    workStacks workRegisters a₁ (registers_injective (by decide)) degreeStacks_injective hnTrace
  let b := GreedyRoundFrame.result (registers (by decide)) degreeStacks 0 1
    workStacks workRegisters a₁ (output rows vertices)
  have hstart : embedState (registers (by decide)) degreeStacks a₁ (source a₁) = a₁ :=
    GreedyRoundFrame.embed_project _ _ (registers_injective (by decide))
      degreeStacks_injective a₁
  rw [hstart] at hrun
  change Eval (.seq degreeCall clearWork) u a₁ b at hrun
  have hbits : stackBits a₁.stacks = stackBits a.stacks +
      (GreedySelectVertexProgram.vertexWire vertices).length := by
    simpa [a₁, prepared, hv] using GreedyRoundActivePhase.copy_bits a Port.vertices 7
  have hsource := source_bits_le a₁
  have hlive : stackBits a₁.stacks + stackBits (source a₁).stacks ≤
      11 * (stackBits a.stacks + (GreedySelectVertexProgram.vertexWire vertices).length) := by
    omega
  have hbound : u ≤ GreedyRoundFrame.invokeBudget
      (tableBudget m rows.length vertices.length)
      (11 * (stackBits a.stacks + (GreedySelectVertexProgram.vertexWire vertices).length)) 16 10 := by
    apply hu.trans
    change GreedyRoundFrame.invokeBudget n
      (stackBits a₁.stacks + stackBits (source a₁).stacks) 16 10 ≤ _
    unfold GreedyRoundFrame.invokeBudget tableBudget
    omega
  refine ⟨_, b, ?_, hcopy.seq hrun, ?_, ?_, ?_, ?_, ?_⟩
  · unfold budget
    omega
  · have h := GreedyRoundFrame.result_output (registers (by decide)) degreeStacks 0 1
      workStacks workRegisters a₁ (output rows vertices) degreeStacks_injective 8 (by decide)
    exact h
  · intro j hj hjs
    by_cases hjp : j = Port.pool
    · subst j
      have h := GreedyRoundFrame.result_output (registers (by decide)) degreeStacks 0 1
        workStacks workRegisters a₁ (output rows vertices) degreeStacks_injective 6 (by decide)
      exact h.trans hp.symm
    · have hnot : ¬ ∃ i, degreeStacks i = j := by
        rintro ⟨i, hi⟩
        rcases degreeStacks_range i with hlo | hpool | hscores
        · have hval := congrArg (fun k : Fin 64 => k.val) hi
          omega
        · exact hjp (hi.symm.trans hpool)
        · exact hjs (hi.symm.trans hscores)
      exact (GreedyRoundFrame.result_frame (registers (by decide)) degreeStacks 0 1
        workStacks workRegisters a₁ (output rows vertices) j hnot
        (high_not_work j (by omega))).trans (prepared_high a j (by omega))
  · intro j hj
    exact GreedyRoundFrame.result_cleared (registers (by decide)) degreeStacks 0 1
      workStacks workRegisters a₁ (output rows vertices) j hj
  · intro j hj
    exact CallWorkspace.reset_register 0 1 workStacks workRegisters
      (embedState (registers (by decide)) degreeStacks a₁ (output rows vertices)) j hj
  · intro j hj
    have h0 : j ≠ 0 := by intro h; subst j; simp at hj
    have h1 : j ≠ 1 := by intro h; subst j; simp at hj
    have hnot : ¬ ∃ i : Fin 6, registers (by decide) i = j := by
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      have hlt := i.isLt
      change i.val = j.val at hv
      omega
    have h := GreedyRoundFrame.result_register_frame (registers (by decide)) degreeStacks 0 1
      workStacks workRegisters a₁ (output rows vertices) j h0 h1
      (high_not_workRegisters j hj) hnot
    exact h.trans (by simp [a₁, prepared, afterCopy, readRegs, h0, h1])

end Sudoku.GreedyRoundScorePhase
