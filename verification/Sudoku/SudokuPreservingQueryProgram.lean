import Sudoku.SudokuInputProgram
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Reusable native clue queries: the retained serialized board is physically
copied before each call, and the consumed suffix is physically erased after it.
-/

namespace Sudoku.SudokuPreservingQueryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 8 8
abbrev Code := Cmd 8 8

def data (r : Fin 8 → Bool)
    (source payload index clue candidate answer board scratch : List Bool) : Data :=
  ⟨r, ![source, payload, index, clue, candidate, answer, board, scratch]⟩

def queryStacks (i : Fin 6) : Fin 8 := ⟨i.val, by omega⟩

theorem queryStacks_injective : Function.Injective queryStacks := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin 8 => i.val) h

abbrev copyBoard : Code := .call (StackRoutines.copyProgram 6 0 7 0 1)
abbrev query : Code := .call (ProgramLinking.liftProgram
  SudokuInputQueryProgram.boardProgram id queryStacks)
abbrev cleanup : Code := .call (StackRoutines.clearProgram 0 0 1)
abbrev command : Code := .seq copyBoard (.seq query cleanup)
def program := compiled command 6 5

private theorem copyBoard_eval (board index candidate : List Bool) :
    Eval copyBoard (7 * board.length + 5)
      (data (fun _ => false) [] [] index [] candidate [] board [])
      (data (fun _ => false) board [] index [] candidate [] board []) := by
  have h := copy_eval
    (data (fun _ => false) [] [] index [] candidate [] board [])
    6 0 7 0 1 (by decide) (by decide) (by decide) (by decide) rfl
  convert h using 1
  · simp [data]
  · apply state_ext
    · funext i
      simp [afterCopy, data, readRegs]
    · funext i
      fin_cases i <;> simp [afterCopy, data, StackRoutines.copyStacks]

private theorem query_embedding (frame : Data) (r : Fin 8 → Bool)
    (src pay idx clue candidate answer : List Bool) :
    embedState id queryStacks frame
      (SudokuInputQueryProgram.data r src pay idx clue candidate answer) =
        data r src pay idx clue candidate answer (frame.stacks 6) (frame.stacks 7) := by
  apply embedState_eq id queryStacks Function.injective_id queryStacks_injective
  · intro i; rfl
  · intro i; fin_cases i <;> rfl
  · intro j hj; exact False.elim (hj ⟨j, rfl⟩)
  · intro j hj
    fin_cases j
    · exact False.elim (hj ⟨0, rfl⟩)
    · exact False.elim (hj ⟨1, rfl⟩)
    · exact False.elim (hj ⟨2, rfl⟩)
    · exact False.elim (hj ⟨3, rfl⟩)
    · exact False.elim (hj ⟨4, rfl⟩)
    · exact False.elim (hj ⟨5, rfl⟩)
    · rfl
    · rfl

private theorem cleanup_eval (r : Fin 8 → Bool) (suffix board : List Bool) (answer : Bool) :
    Eval cleanup (2 * suffix.length + 3)
      (data r suffix [] [] [] [] [answer] board [])
      (data (readRegs r 0 1 none) [] [] [] [] [] [answer] board []) := by
  have h := ListRegisterProgram.clear_run (0 : Fin 8) (0 : Fin 8) 1 r
    (data r suffix [] [] [] [] [answer] board []).stacks
  have hstack : StackRoutines.clearStacks (0 : Fin 8)
      (data r suffix [] [] [] [] [answer] board []).stacks =
      (data (readRegs r 0 1 none) [] [] [] [] [] [answer] board []).stacks := by
    funext i
    fin_cases i <;> simp [data, StackRoutines.clearStacks]
  change ListRegisterProgram.Run (StackRoutines.clearProgram (0 : Fin 8) (0 : Fin 8) 1)
    (2 * suffix.length + 3) r
    (data r suffix [] [] [] [] [answer] board []).stacks (readRegs r 0 1 none)
    (StackRoutines.clearStacks 0 (data r suffix [] [] [] [] [answer] board []).stacks) at h
  rw [hstack] at h
  apply Eval.call
  exact h

private theorem suffix_length_le (before rest : List (List Bool)) (row : List Bool) :
    (ProgramEncoding.encodeRecords rest).length ≤
      (ProgramEncoding.encodeRecords (before ++ row :: rest)).length := by
  induction before with
  | nil =>
    simp [ProgramEncoding.encodeRecords, Encoding.length_encodeList_cons]
  | cons first before ih =>
    simp only [List.cons_append, ProgramEncoding.encodeRecords,
      Encoding.length_encodeList_cons] at *
    omega

/-- The retained board is unchanged after the query; all query work stacks
are empty apart from the returned answer bit. No hidden recopy or erasure
occurs between successive calls to this fixed command. -/
theorem command_eval (width : ℕ) (before rest : List (List Bool))
    (clue symbol : ℕ) (index : List Bool) (hindex : index.length = before.length) :
    let board := Encoding.encodeNat width ++ ProgramEncoding.encodeRecords
      (before ++ Encoding.encodeNat clue :: rest)
    ∃ t ≤ 2 * width + GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
        12 * (max (clue + 1) (symbol + 2) + 1) + 24 + 9 * board.length + 8,
      ∃ rf : Fin 8 → Bool,
      Eval command t (data (fun _ => false) [] [] index []
        (Encoding.encodeNat (symbol + 1)) [] board [])
        (data rf [] [] [] [] [] [decide (clue = 0 ∨ clue = symbol + 1)] board []) := by
  dsimp only
  let board := Encoding.encodeNat width ++ ProgramEncoding.encodeRecords
    (before ++ Encoding.encodeNat clue :: rest)
  let frame := data (fun _ => false) board [] index []
    (Encoding.encodeNat (symbol + 1)) [] board []
  obtain ⟨rf, t, ht, htrace⟩ :=
    SudokuInputQueryProgram.full_query_run width before rest clue symbol index hindex
  have hquery := eval_call_lifted SudokuInputQueryProgram.boardProgram id queryStacks frame
    Function.injective_id queryStacks_injective htrace
  rw [query_embedding, query_embedding] at hquery
  change Eval query t frame
    (data rf (ProgramEncoding.encodeRecords rest) [] [] [] []
      [decide (clue = 0 ∨ clue = symbol + 1)] board []) at hquery
  have hcopy := copyBoard_eval board index (Encoding.encodeNat (symbol + 1))
  have hclean := cleanup_eval rf (ProgramEncoding.encodeRecords rest) board
    (decide (clue = 0 ∨ clue = symbol + 1))
  refine ⟨_, ?_, _, hcopy.seq (hquery.seq hclean)⟩
  have hs : (ProgramEncoding.encodeRecords rest).length ≤ board.length := by
    have hh := suffix_length_le before rest (Encoding.encodeNat clue)
    dsimp [board]
    rw [List.length_append]
    omega
  change (7 * board.length + 5) +
      (t + (2 * (ProgramEncoding.encodeRecords rest).length + 3)) ≤
    2 * width + GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
      12 * (max (clue + 1) (symbol + 2) + 1) + 24 + 9 * board.length + 8
  omega

/-- One primitive program serves every repeated query with a fixed compiler
constant. Copying, parsing, table scanning, comparison and cleanup are counted. -/
theorem query_primitive (width : ℕ) (before rest : List (List Bool))
    (clue symbol : ℕ) (index : List Bool) (hindex : index.length = before.length) :
    let board := Encoding.encodeNat width ++ ProgramEncoding.encodeRecords
      (before ++ Encoding.encodeNat clue :: rest)
    ∃ rf : Fin 8 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (2 * width + GreedyIndexLookupProgram.prefixCost before +
          9 * (clue + 1) + 12 * (max (clue + 1) (symbol + 2) + 1) +
          24 + 9 * board.length + 9))
        (primitiveCfg program ((data (fun _ => false) [] [] index []
          (Encoding.encodeNat (symbol + 1)) [] board []).withPC (some program.entry)))
        (primitiveCfg program ((data rf [] [] [] [] []
          [decide (clue = 0 ∨ clue = symbol + 1)] board []).withPC none)) := by
  dsimp only
  obtain ⟨t, ht, rf, he⟩ := command_eval width before rest clue symbol index hindex
  refine ⟨rf, ?_⟩
  exact (primitive_trace program (compiled_halt_trace he 6 5)).mono
    (Nat.mul_le_mul_left _ (by omega))

end Sudoku.SudokuPreservingQueryProgram
