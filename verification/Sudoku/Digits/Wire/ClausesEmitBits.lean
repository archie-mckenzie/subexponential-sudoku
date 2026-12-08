import Sudoku.SerializationWire

/-! Bit chunks for emitting a canonical clause from a bounded tuple
of numeric counters. A zero counter ends the clause. A positive
counter is the literal number plus one. -/
namespace Sudoku.Frontier.DigitWireClausesEmit

open OAI.Algorithms.SubexponentialSAT
open SerializationWire

/-- The head of a zero-padded tuple terminates decoding. -/
def fromCoordinates : List ℕ → List ℕ
  | [] | 0 :: _ => []
  | (a+1) :: as => a :: fromCoordinates as

/-- The tag and the encoded unary literal can be emitted with
four identical bits for every unit of the positive counter. -/
def positiveChunk (counter : ℕ) : List Bool :=
  (List.range counter).flatMap (fun _ => [true, true, true, true]) ++ [true, false, true, false]

private theorem flatMap_range_const_succ (n : ℕ) (pattern : List Bool) :
    ((List.range (n+1)).flatMap (fun _ => pattern)) =
      pattern ++ (List.range n).flatMap (fun _ => pattern) := by
  rw [List.range_succ_eq_map]
  simp [List.flatMap_map]

theorem positiveChunk_succ (a : ℕ) :
    positiveChunk (a+1) = [true,true] ++ literalFragment a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : positiveChunk ((a+1)+1) =
        [true,true,true,true] ++ positiveChunk (a+1) := by
      unfold positiveChunk
      rw [flatMap_range_const_succ]
      simp
    rw [h, ih, literalFragment_succ]
    rfl

def chunkBody : List ℕ → List Bool
  | [] | 0 :: _ => [true,false,false]
  | (a+1) :: as => positiveChunk (a+1) ++ chunkBody as

@[simp] theorem chunkBody_correct (coords : List ℕ) :
    chunkBody coords = clauseFragment (fromCoordinates coords) := by
  induction coords with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | zero => rfl
    | succ a => simp [chunkBody, fromCoordinates, positiveChunk_succ, ih]

end Sudoku.Frontier.DigitWireClausesEmit
