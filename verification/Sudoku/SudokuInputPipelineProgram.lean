import Sudoku.SudokuCandidateIteratorProgram
import Sudoku.SudokuScopeArithmeticProgram
import Sudoku.SudokuPreservingQueryProgram
import Sudoku.UnaryScopeMaskProgram
import Sudoku.DPRecordEmitProgram
import Sudoku.SudokuHeaderProgram
import OAI.Algorithms.SubexponentialSAT.CounterPrograms
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram

/-!
A concrete fixed instruction composition for the complete Sudoku frontend.
It emits every candidate's requirement mask and a separate compatibility word,
both in arithmetic candidate order. This file defines the finite pipeline and
its intermediate workspace predicates. The execution theorem must be assembled
from its native component traces; defining this program alone does not claim
that correctness or a running-time bound has been proved.
-/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 8 40
abbrev Code := Cmd 8 40
abbrev atom (a : StructuredProgram.Atom 8 40) : Code := .base (.atom a)

def reg2 : Fin 2 → Fin 8 := Fin.castLE (by decide)
def reg3 : Fin 3 → Fin 8 := Fin.castLE (by decide)
def reg6 : Fin 6 → Fin 8 := Fin.castLE (by decide)

def seq : List Code → Code
  | [] => .base .skip
  | c :: cs => .seq c (seq cs)

def push (port : Fin 40) (bit : Bool) : Code :=
  .seq (atom (.set 0 bit)) (atom (.push port 0))

/-- Only fixed constructor tags 0,...,4 instantiate this code generator. -/
def tagCode (port : Fin 40) : ℕ → Code
  | 0 => .base .skip
  | k + 1 => .seq (push port true) (tagCode port k)

abbrev copy (src dst tmp : Fin 40) : Code :=
  .call (StackRoutines.copyProgram src dst tmp 0 1)
abbrev transfer (src dst : Fin 40) : Code :=
  .call (StackRoutines.transferProgram src dst 0 1)
abbrev clear (port : Fin 40) : Code :=
  .call (StackRoutines.clearProgram port 0 1)

def arithmeticPorts (target : Fin 40) (digits : Fin 4 → Fin 40) : Fin 9 → Fin 40 :=
  ![target, 0, 34, 35, 36, digits 0, digits 1, digits 2, digits 3]

def pack (target : Fin 40) (tag : ℕ) (digits : Fin 4 → Fin 40) : Code :=
  .seq (tagCode target tag) (.call (ProgramLinking.liftProgram
    SudokuScopeArithmeticProgram.program reg3 (arithmeticPorts target digits)))

abbrev header : Code := .call (ProgramLinking.liftProgram
  SudokuHeaderProgram.program reg2 (![0, 16] : Fin 2 → Fin 40))

abbrev countWidth : Code := .call (ProgramLinking.liftProgram
  CounterPrograms.lengthProgram reg3 (![16, 37, 36] : Fin 3 → Fin 40))

/-- Read b from the actual input, retain the board, and compute both unary
and binary `4*b^4`. The native length counter constructs the binary word. -/
def initializeInput : Code := seq [
  copy 0 15 2,
  header,
  clear 0,
  transfer 16 0,
  push 1 false,
  pack 38 4 ![16, 26, 27, 29],
  copy 38 16 2,
  RegisterResetProgram.all,
  countWidth]

def maskPorts (i : Fin 10) : Fin 40 := ⟨16 + i.val, by omega⟩

abbrev emitMask : Code := .call (ProgramLinking.liftProgram
  DPRecordEmitProgram.emitProgram reg3 (![29, 16, 1, 30] : Fin 4 → Fin 40))

/-- All b^6 masks are emitted, including clue-incompatible placements. The
four fixed digit projections are exactly cell, row, column, and block. -/
def maskLeaf : Code := seq [
  copy 38 16 2,
  pack 17 0 ![3, 4, 5, 6],
  pack 18 1 ![3, 4, 7, 8],
  pack 19 2 ![5, 6, 7, 8],
  pack 20 3 ![3, 5, 7, 8],
  .call (ProgramLinking.liftProgram
    (compiled UnaryScopeMaskProgram.command 0 0) reg6 maskPorts),
  emitMask]

abbrev reverseRecords : Code := .call (ProgramLinking.liftProgram
  SubexpNormalizeProgram.reverseRecordsProgram reg3
    (![1, 30, 39, 31] : Fin 4 → Fin 40))

def cluePorts : Fin 8 → Fin 40 := ![30, 31, 26, 32, 16, 28, 15, 33]

abbrev clueQuery : Code := .call (ProgramLinking.liftProgram
  SudokuPreservingQueryProgram.program id cluePorts)

/-- The cell and symbol descriptors are constructed by actual arithmetic
calls. A preserving native board query emits one compatibility bit per rank. -/
def compatibilityLeaf : Code := seq [
  pack 26 0 ![3, 4, 5, 6],
  pack 27 0 ![2, 29, 7, 8],
  push 27 true,
  push 16 false,
  transfer 27 16,
  RegisterResetProgram.all,
  clueQuery,
  atom (.pop 28 7 6),
  atom (.push 1 7)]

/-- There are two fixed six-coordinate traversals. Actual record reversal
restores mask order, and an actual transfer restores compatibility-bit order.
The empty board width still physically writes the mask-list terminator. -/
def command : Code := seq [
  initializeInput,
  SudokuCandidateIteratorProgram.sixCoordinates maskLeaf,
  push 39 false,
  reverseRecords,
  copy 38 17 2,
  clear 38,
  SudokuCandidateIteratorProgram.sixCoordinates compatibilityLeaf,
  transfer 1 38]

def program := compiled command 0 39

/-- The common loop invariant retains explicit scalar and input data while
all candidate, counter, and arithmetic workspace starts empty. -/
def Ready (b : ℕ) (board nBinary : List Bool) (d : Data) : Prop :=
  d.stacks 0 = List.replicate b true ∧ d.stacks 15 = board ∧
  d.stacks 37 = nBinary ∧ BinaryArithmetic.toNat nBinary = 4 * b ^ 4 ∧
  (∀ i : Fin 6, d.stacks (SudokuCandidateIteratorProgram.coordinate i) = []) ∧
  (∀ i : Fin 6, d.stacks (SudokuCandidateIteratorProgram.remaining i) = []) ∧
  (∀ j : Fin 40, j = 0 ∨ j = 1 ∨ j = 15 ∨ j = 17 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨
    d.stacks j = [])

/-- The first traversal preserves this width word and every global rank. -/
def MasksReady (b : ℕ) (board nBinary : List Bool) (d : Data) : Prop :=
  Ready b board nBinary d ∧ d.stacks 17 = [] ∧
    d.stacks 38 = List.replicate (4 * b ^ 4) true

/-- The second traversal preserves the complete ascending candidate family. -/
def CompatibilityReady (b : ℕ) (board nBinary masks : List Bool) (d : Data) : Prop :=
  Ready b board nBinary d ∧ d.stacks 17 = List.replicate (4 * b ^ 4) true ∧
    d.stacks 38 = [] ∧ d.stacks 39 = masks

end Sudoku.SudokuInputPipelineProgram
