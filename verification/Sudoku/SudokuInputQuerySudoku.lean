import Sudoku.SudokuInputProgram
import Sudoku.SudokuBoardEncoding

/-! Uniform native clue queries on the explicit Sudoku board representation.
The table-query theorem accepts a framed clue table; the full-query theorem
also reads the unary block-width header from the serialized board. Reusable
board copying and cleanup are supplied by `SudokuPreservingQueryProgram`.
-/

namespace Sudoku.SudokuInputQueryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open InputIndices

private theorem boardCodes_get {b : ℕ} (board : Board b) (c : Cell b) :
    (boardCodes board)[(cellEquiv b c).val]'(by
      simpa only [boardCodes_length] using (cellEquiv b c).isLt) =
      (clueCode (board c)).val := by
  simp only [boardCodes, List.getElem_map, List.getElem_finRange]
  change (match board ((cellEquiv b).symm (cellEquiv b c)) with
    | none => 0
    | some s => (coordEquiv b s).val + 1) = (clueCode (board c)).val
  rw [Equiv.symm_apply_apply]
  cases board c <;> rfl

def cluePrefix {b : ℕ} (board : Board b) (e : Candidate b) : List ℕ :=
  (boardCodes board).take (cellEquiv b e.1).val

def clueRest {b : ℕ} (board : Board b) (e : Candidate b) : List ℕ :=
  (boardCodes board).drop ((cellEquiv b e.1).val + 1)

theorem clue_decomposition {b : ℕ} (board : Board b) (e : Candidate b) :
    cluePrefix board e ++ (clueCode (board e.1)).val :: clueRest board e =
      boardCodes board := by
  have hi : (cellEquiv b e.1).val < (boardCodes board).length := by
    simpa only [boardCodes_length] using (cellEquiv b e.1).isLt
  unfold cluePrefix clueRest
  rw [← boardCodes_get board e.1, List.getElem_cons_drop hi, List.take_append_drop]

@[simp] theorem cluePrefix_length {b : ℕ} (board : Board b) (e : Candidate b) :
    (cluePrefix board e).length = (cellEquiv b e.1).val := by
  rw [cluePrefix, List.length_take, boardCodes_length,
    Nat.min_eq_left (cellEquiv b e.1).isLt.le]

/-- Native execution of one candidate's clue test. The same primitive
program and same bound apply to every cell, symbol and board of this width. -/
theorem sudoku_query_primitive {b : ℕ} (board : Board b) (e : Candidate b) :
    ∃ rf : Fin 8 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (100 * (b ^ 2 + 2) * (b ^ 4 + 1)))
        (primitiveCfg program ((data (fun _ => false)
          (ProgramEncoding.encodeRecords ((boardCodes board).map Encoding.encodeNat))
          [] (List.replicate (cellEquiv b e.1).val false) []
          (Encoding.encodeNat ((coordEquiv b e.2).val + 1)) []).withPC (some program.entry)))
        (primitiveCfg program ((data rf
          (ProgramEncoding.encodeRecords ((clueRest board e).map Encoding.encodeNat))
          [] [] [] [] [allowed board e]).withPC none)) := by
  have hp : ∀ a ∈ cluePrefix board e, a ≤ b ^ 2 := by
    intro a ha
    exact boardCodes_bound board a (List.mem_of_mem_take ha)
  have hc : (clueCode (board e.1)).val ≤ b ^ 2 := by
    have h := (clueCode (board e.1)).isLt
    omega
  have hs : (coordEquiv b e.2).val + 1 ≤ b ^ 2 := (coordEquiv b e.2).isLt
  obtain ⟨rf, hr⟩ := bounded_query_primitive (cluePrefix board e) (clueRest board e)
    (clueCode (board e.1)).val (coordEquiv b e.2).val (b ^ 2) hp hc hs
  have hout : decide ((clueCode (board e.1)).val = 0 ∨
      (clueCode (board e.1)).val = (coordEquiv b e.2).val + 1) = allowed board e := by
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
      (allowed_iff_clueCodes board e).symm)
  have hwire : (cluePrefix board e).map Encoding.encodeNat ++
      Encoding.encodeNat (clueCode (board e.1)).val ::
        (clueRest board e).map Encoding.encodeNat =
      (boardCodes board).map Encoding.encodeNat := by
    simpa only [List.map_append, List.map_cons] using
      congrArg (List.map Encoding.encodeNat) (clue_decomposition board e)
  rw [hwire, cluePrefix_length, hout] at hr
  refine ⟨rf, hr.mono (Nat.mul_le_mul_left _ ?_)⟩
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (cellEquiv b e.1).isLt.le 1)


private theorem encodeRecords_map_nats (xs : List ℕ) :
    ProgramEncoding.encodeRecords (xs.map Encoding.encodeNat) =
      Encoding.encodeList Encoding.encodeNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [ProgramEncoding.encodeRecords, Encoding.encodeList] using
      congrArg (fun tail => true :: (Encoding.frame (Encoding.encodeNat x) ++ tail)) ih

/-- Full serialized-board version of the uniform clue query, including the
read of the block-width header and all variable-length clue records. The
runtime query index and candidate symbol occupy their explicit query ports. -/
theorem sudoku_full_query_primitive {b : ℕ} (board : Board b) (e : Candidate b) :
    ∃ rf : Fin 8 → Bool,
      Computation.RunsIn (primitive boardProgram).step
        (primitiveOverhead boardProgram *
          (100 * (b ^ 2 + 2) * (b ^ 4 + 1) + 2 * b + 4))
        (primitiveCfg boardProgram ((data (fun _ => false) (boardWire board)
          [] (List.replicate (cellEquiv b e.1).val false) []
          (Encoding.encodeNat ((coordEquiv b e.2).val + 1)) []).withPC
            (some boardProgram.entry)))
        (primitiveCfg boardProgram ((data rf
          (ProgramEncoding.encodeRecords ((clueRest board e).map Encoding.encodeNat))
          [] [] [] [] [allowed board e]).withPC none)) := by
  have hp : ∀ a ∈ cluePrefix board e, a ≤ b ^ 2 := by
    intro a ha
    exact boardCodes_bound board a (List.mem_of_mem_take ha)
  have hc : (clueCode (board e.1)).val ≤ b ^ 2 := by
    have h := (clueCode (board e.1)).isLt
    omega
  have hs : (coordEquiv b e.2).val + 1 ≤ b ^ 2 := (coordEquiv b e.2).isLt
  obtain ⟨rf, hr⟩ := full_query_primitive b ((cluePrefix board e).map Encoding.encodeNat)
    ((clueRest board e).map Encoding.encodeNat) (clueCode (board e.1)).val
    (coordEquiv b e.2).val (List.replicate (cellEquiv b e.1).val false) (by simp)
  have hout : decide ((clueCode (board e.1)).val = 0 ∨
      (clueCode (board e.1)).val = (coordEquiv b e.2).val + 1) = allowed board e := by
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
      (allowed_iff_clueCodes board e).symm)
  have hwire : (cluePrefix board e).map Encoding.encodeNat ++
      Encoding.encodeNat (clueCode (board e.1)).val ::
        (clueRest board e).map Encoding.encodeNat =
      (boardCodes board).map Encoding.encodeNat := by
    simpa only [List.map_append, List.map_cons] using
      congrArg (List.map Encoding.encodeNat) (clue_decomposition board e)
  rw [hwire, encodeRecords_map_nats, hout] at hr
  refine ⟨rf, hr.mono (Nat.mul_le_mul_left _ ?_)⟩
  have hpCost := prefixCost_le (cluePrefix board e) (b ^ 2) hp
  rw [cluePrefix_length] at hpCost
  have hm : max ((clueCode (board e.1)).val + 1) ((coordEquiv b e.2).val + 2) ≤
      b ^ 2 + 1 := by omega
  have hi := (cellEquiv b e.1).isLt.le
  have hprod := Nat.mul_le_mul_left (8 * (b ^ 2 + 1) + 10) hi
  nlinarith

end Sudoku.SudokuInputQueryProgram
