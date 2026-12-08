import Sudoku.SudokuWeightedInputProgram
import Sudoku.SudokuRecoveryContextCall
import Sudoku.RecoveryProgramEntry
import Sudoku.CallWorkspace

/-! A clean fixed-machine handoff from the serialized board to the single
input word consumed by solution recovery. Framing, copying, workspace erasure,
and register reset are executed and charged. -/

namespace Sudoku.SudokuRecoveryInputProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open InputIndices
open SubexpIndexWidthProgram (unary)

def weightedPorts (i : Fin 41) : Fin 43 := Fin.castLE (by decide) i
private theorem weightedPorts_injective : Function.Injective weightedPorts := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 43 => i.val) h)

abbrev weightedFrontend : Code := .call (ProgramLinking.liftProgram
  SudokuWeightedInputProgram.program id weightedPorts)
def clearPorts : List (Fin 43) := [17, 37, 38, 39, 40, 41]
abbrev cleanup : Code := CallWorkspace.reset 0 1 clearPorts (List.finRange 8)
def command : Code := .seq weightedFrontend (.seq contextCall cleanup)
def program := compiled command 0 42

def context (b : ℕ) (nBinary : List Bool) : List Bool :=
  SudokuContextProgram.context nBinary (staticWire b) (SudokuWeightedInputProgram.weightedWire b)

def output {b : ℕ} (board : Board b) (nBinary : List Bool) : List Bool :=
  RecoveryProgramEntry.inputWord (context b nBinary) (compatibilityMask board)

theorem context_output {b : ℕ} (board : Board b) (nBinary : List Bool) :
    SudokuContextProgram.recoveryInput nBinary (staticWire b)
      (SudokuWeightedInputProgram.weightedWire b) (compatibilityMask board) = output board nBinary := by
  simp [output, context, RecoveryProgramEntry.inputWord,
    SudokuContextProgram.recoveryInput, SudokuContextProgram.frame_eq_wire]

def fieldBound (b : ℕ) : ℕ :=
  (4 * b ^ 4 + 1) + SudokuWeightedInputProgram.maskWireBound b +
    (8 * b ^ 4 + 2 * b ^ 6 + 4) * b ^ 6

def sourceBudget (b : ℕ) : ℕ :=
  SudokuWeightedInputProgram.sourceBudget b + 51 * fieldBound b + 9 * b ^ 6 + 8 * b ^ 4 + 152

private theorem weighted_initial (input : List Bool) :
    embedState id weightedPorts (StructuredProgram.ioState 0 input : Data)
      (StructuredProgram.ioState 0 input : SudokuWeightedInputProgram.Data) =
      (StructuredProgram.ioState 0 input : Data) := by
  apply embedState_eq id weightedPorts Function.injective_id weightedPorts_injective
  · intro i; rfl
  · intro i
    change (if weightedPorts i = 0 then input else []) = (if i = 0 then input else [])
    have hi : weightedPorts i = 0 ↔ i = 0 := by
      constructor
      · intro h
        apply weightedPorts_injective
        exact h
      · rintro rfl
        rfl
    simp only [hi]
  · intro i hi; exact False.elim (hi ⟨i, rfl⟩)
  · intro i _; rfl

/-- Exact single-wire input for the executing recovery machine. The final
state is clean, so no unmeasured workspace replacement occurs at handoff. -/
theorem program_run {b : ℕ} (board : Board b) :
    ∃ nBinary, BinaryArithmetic.toNat nBinary = 4 * b ^ 4 ∧
      nBinary.length ≤ 4 * b ^ 4 + 1 ∧
      RunsIn program (sourceBudget b)
        (initial program (boardWire board)) (terminal program (output board nBinary)) := by
  obtain ⟨nb, small, hweighted, h17, h37, hv, hnbLen, h38, h39, h40, hclean⟩ :=
    SudokuWeightedInputProgram.program_run board
  obtain ⟨tw, htw, htrace⟩ := hweighted
  let input : Data := StructuredProgram.ioState 0 (boardWire board)
  let a := embedState id weightedPorts input small
  have hw := eval_call_lifted SudokuWeightedInputProgram.program id weightedPorts input
    Function.injective_id weightedPorts_injective
    (a := (StructuredProgram.ioState 0 (boardWire board) : SudokuWeightedInputProgram.Data))
    (b := small) htrace
  rw [weighted_initial] at hw
  have ha (i : Fin 41) : a.stacks (weightedPorts i) = small.stacks i :=
    embedState_stack id weightedPorts input small weightedPorts_injective i
  have haExtra (j : Fin 43) (hj : 41 ≤ j.val) : a.stacks j = [] := by
    rw [embedState_stack_frame id weightedPorts input small j]
    · have hj0 : j ≠ 0 := by intro h; subst j; omega
      simp [input, StructuredProgram.ioState, hj0]
    · rintro ⟨i, hi⟩
      have hh := congrArg Fin.val hi
      have := i.isLt
      simp only [weightedPorts, Fin.val_castLE] at hh
      omega
  have haclean : ∀ j : Fin 43, j = 17 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ a.stacks j = [] := by
    intro j
    by_cases hj : j.val < 41
    · let i : Fin 41 := ⟨j.val, hj⟩
      have hi : weightedPorts i = j := Fin.ext rfl
      rw [← hi, ha i]
      rcases hclean i with h | h | h | h | h | h
      · exact Or.inl (congrArg weightedPorts h)
      · exact Or.inr (Or.inl (congrArg weightedPorts h))
      · exact Or.inr (Or.inr (Or.inl (congrArg weightedPorts h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg weightedPorts h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg weightedPorts h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · have he := haExtra j (by omega)
      simp [he]
  have ha17 : a.stacks 17 = unary (4 * b ^ 4) := (ha 17).trans h17
  have ha37 : a.stacks 37 = nb := (ha 37).trans h37
  have ha38 : a.stacks 38 = compatibilityMask board := (ha 38).trans h38
  have ha39 : a.stacks 39 = staticWire b := (ha 39).trans h39
  have ha40 : a.stacks 40 = SudokuWeightedInputProgram.weightedWire b := (ha 40).trans h40
  obtain ⟨f, hf, hsf⟩ := context_eval nb (staticWire b)
    (SudokuWeightedInputProgram.weightedWire b) (compatibilityMask board) a
    ha37 ha39 ha40 ha38
    (by simpa using haclean 41) (by simpa using haclean 1)
    (by simpa using haclean 2) (by simpa using haclean 3) (by simpa using haclean 42)
  let out := CallWorkspace.resetState 0 1 clearPorts (List.finRange 8) f
  have hreset := CallWorkspace.reset_eval (0 : Fin 8) 1 clearPorts (List.finRange 8) f
  have hout : out = (StructuredProgram.ioState 42 (output board nb) : Data) := by
    apply state_ext
    · funext i
      exact CallWorkspace.reset_register 0 1 clearPorts (List.finRange 8) f i (by simp)
    · funext j
      rw [CallWorkspace.reset_stack]
      by_cases hj42 : j = 42
      · subst j
        simp [clearPorts, hsf, StructuredProgram.ioState, context_output]
      · by_cases hj : j ∈ clearPorts
        · simp [hj, StructuredProgram.ioState, hj42]
        · have hj41 : j ≠ 41 := by intro h; subst j; simp [clearPorts] at hj
          have he : a.stacks j = [] := by
            rcases haclean j with h | h | h | h | h | h
            · subst j; simp [clearPorts] at hj
            · subst j; simp [clearPorts] at hj
            · subst j; simp [clearPorts] at hj
            · subst j; simp [clearPorts] at hj
            · subst j; simp [clearPorts] at hj
            · exact h
          simp [hj, hsf, StructuredProgram.ioState, hj42, hj41, he]
  change Eval cleanup _ f out at hreset
  rw [hout] at hreset
  have hall := hw.seq (hf.seq hreset)
  have hrun := compiled_io_trace (0 : Fin 43) 42 hall
  change Trace program _ _ _ at hrun
  refine ⟨nb, hv, hnbLen, ⟨_, ?_, hrun⟩⟩
  have hclear := CallWorkspace.reset_time_le (0 : Fin 8) 1 clearPorts (List.finRange 8) f
  have hctx : (SudokuContextProgram.context nb (staticWire b)
      (SudokuWeightedInputProgram.weightedWire b)).length =
      2 * (nb.length + (staticWire b).length +
        (SudokuWeightedInputProgram.weightedWire b).length) + 3 := by
    simp [SudokuContextProgram.context, Encoding.length_frame]
    omega
  have hclear' : CallWorkspace.clearTime (0 : Fin 8) 1 clearPorts f + 8 ≤
      2 * (4 * b ^ 4 + nb.length + (compatibilityMask board).length + (staticWire b).length +
        (SudokuWeightedInputProgram.weightedWire b).length +
        (SudokuContextProgram.context nb (staticWire b)
          (SudokuWeightedInputProgram.weightedWire b)).length) + 26 := by
    simpa [clearPorts, hsf, ha17, ha37, ha38, ha39, ha40, unary, Nat.add_assoc] using hclear
  have hmask := staticWire_length_le b
  have hpairs := SudokuWeightedInputProgram.weightedWire_length b
  have hcompat : (compatibilityMask board).length = b ^ 6 := compatibilityMask_length board
  unfold sourceBudget fieldBound
  simp only [List.length_finRange]
  unfold SudokuContextProgram.cost
  rw [hctx, hpairs, hcompat] at hclear'
  rw [hpairs, hcompat]
  change (staticWire b).length ≤ SudokuWeightedInputProgram.maskWireBound b at hmask
  omega

theorem sourceBudget_le (b : ℕ) : sourceBudget b ≤ 2000000 * (b + 1) ^ 20 := by
  have h := SudokuWeightedInputProgram.sourceBudget_le b
  have hp : 1000000 * (b + 1) ^ 20 + 51 * fieldBound b + 9 * b ^ 6 + 8 * b ^ 4 + 152 ≤
      2000000 * (b + 1) ^ 20 := by
    unfold fieldBound SudokuWeightedInputProgram.maskWireBound
    ring_nf
    omega
  unfold sourceBudget
  omega

/-- Uniform bound in the number of cells, including serialization and cleanup. -/
theorem sourceBudget_cells (b : ℕ) : sourceBudget b ≤ 2000000 * (b ^ 4 + 1) ^ 20 := by
  apply (sourceBudget_le b).trans
  gcongr
  exact Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) b

/-- One fixed primitive implementation produces the exact physical recovery
input from the original board wire. -/
theorem program_primitive {b : ℕ} (board : Board b) :
    ∃ nBinary, BinaryArithmetic.toNat nBinary = 4 * b ^ 4 ∧
      nBinary.length ≤ 4 * b ^ 4 + 1 ∧
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * sourceBudget b)
        ((primitive program).init (boardWire board))
        (primitiveCfg program (terminal program (output board nBinary))) := by
  obtain ⟨nb, hv, hlen, hr⟩ := program_run board
  exact ⟨nb, hv, hlen, by simpa only [primitive_initial] using
    BitProgram.primitive_execution program hr⟩

end Sudoku.SudokuRecoveryInputProgram
