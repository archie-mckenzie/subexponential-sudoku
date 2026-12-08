import Sudoku.GreedyActiveMaskDriver
import Sudoku.GreedyIndexRecordsProgram
import Sudoku.GreedyDegreeProgram
import Sudoku.GreedyCandidateFilterProgram
import Sudoku.GreedyDegreeTableProgram
import Sudoku.GreedySelectVertexProgram
import Sudoku.GreedyQueryUpdateCorrectness
import Sudoku.GreedyControllerProgram
import Sudoku.GreedyRoundFrame

/-!
# Fixed instruction assembly for a greedy container round

The code below connects the concrete mask constructor, index encoder,
popcount, threshold comparison, row filter, degree-table builder, minimum
selector, and accepted/rejected-set update. Every data movement is an actual
copy program and every workspace reset is an actual erasure program.

The port layout and command syntax are constants. The semantic contract for
the complete round must be proved by composing the individual executions;
the declarations of this instruction assembly do not themselves supply that
contract or assert an end-to-end runtime theorem.
-/

namespace Sudoku.GreedyRoundProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 20 64
abbrev Code := Cmd 20 64

namespace Port
abbrev family : Fin 64 := 48
abbrev accepted : Fin 64 := 49
abbrev rejected : Fin 64 := 50
abbrev ground : Fin 64 := 51
abbrev target : Fin 64 := 52
abbrev threshold : Fin 64 := 53
abbrev fuel : Fin 64 := 54
abbrev active : Fin 64 := 55
abbrev vertices : Fin 64 := 56
abbrev count : Fin 64 := 57
abbrev pool : Fin 64 := 58
abbrev scores : Fin 64 := 59
abbrev query : Fin 64 := 60
abbrev copyScratch : Fin 64 := 62
end Port

def registers {n : ℕ} (hn : n ≤ 20) (i : Fin n) : Fin 20 := i.castLE hn

theorem registers_injective {n : ℕ} (hn : n ≤ 20) :
    Function.Injective (registers hn) := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 20 => i.val) h)

def workStacks : List (Fin 64) := (List.finRange 16).map (fun i => i.castLE (by decide))
def workRegisters : List (Fin 20) := (List.finRange 10).map (registers (by decide))
def roundBuffers : List (Fin 64) :=
  [Port.active, Port.vertices, Port.count, Port.pool, Port.scores, Port.query]

/-- Static lists of ports specify fixed finite code, not input-sized loops. -/
abbrev clearWork : Code := CallWorkspace.reset 0 1 workStacks workRegisters
abbrev finishRound : Code :=
  CallWorkspace.reset 0 1 (workStacks ++ roundBuffers) workRegisters

abbrev atom (a : StructuredProgram.Atom 20 64) : Code := .base (.atom a)
abbrev copy (source destination : Fin 64) : Code :=
  .call (StackRoutines.copyProgram source destination Port.copyScratch 0 1)

def activeStacks : Fin 16 → Fin 64 :=
  ![Port.active, 1, 2, 3, 4, 5, 6, 7, 8, Port.family, 10, 11, 12, 13,
    Port.accepted, 15]

def indicesStacks : Fin 4 → Fin 64 := ![Port.vertices, 1, 2, 3]
def countStacks : Fin 2 → Fin 64 := ![0, Port.count]
def thresholdStacks : Fin 2 → Fin 64 := ![Port.count, 0]
def filterStacks : Fin 10 → Fin 64 :=
  ![0, 1, 2, 3, Port.accepted, Port.rejected, 6, 7, Port.pool, 9]
def degreeStacks : Fin 10 → Fin 64 :=
  ![0, 1, 2, 3, 4, 5, Port.pool, 7, Port.scores, 9]
def selectStacks : Fin 10 → Fin 64 :=
  ![Port.scores, 1, 2, 3, 4, 5, 6, 7, Port.vertices, Port.query]
def updateStacks : Fin 8 → Fin 64 :=
  ![Port.query, Port.accepted, Port.rejected, Port.target, 4, 5, 6, 7]

theorem activeStacks_injective : Function.Injective activeStacks := by decide
theorem indicesStacks_injective : Function.Injective indicesStacks := by decide
theorem countStacks_injective : Function.Injective countStacks := by decide
theorem thresholdStacks_injective : Function.Injective thresholdStacks := by decide
theorem filterStacks_injective : Function.Injective filterStacks := by decide
theorem degreeStacks_injective : Function.Injective degreeStacks := by decide
theorem selectStacks_injective : Function.Injective selectStacks := by decide
theorem updateStacks_injective : Function.Injective updateStacks := by decide

abbrev activeCall : Code := .call (ProgramLinking.liftProgram
  GreedyActiveMaskDriver.program (registers (by decide)) activeStacks)
abbrev indicesCall : Code := .call (ProgramLinking.liftProgram
  GreedyIndexRecordsProgram.program (registers (by decide)) indicesStacks)
abbrev countCall : Code := .call (ProgramLinking.liftProgram
  GreedyDegreeProgram.program (registers (by decide)) countStacks)
abbrev thresholdCall : Code := .call (ProgramLinking.liftProgram
  GreedyControllerProgram.Threshold.program (registers (by decide)) thresholdStacks)
abbrev filterCall : Code := .call (ProgramLinking.liftProgram
  GreedyCandidateFilterProgram.program (registers (by decide)) filterStacks)
abbrev degreeCall : Code := .call (ProgramLinking.liftProgram
  GreedyDegreeTableProgram.program (registers (by decide)) degreeStacks)
abbrev selectCall : Code := .call (ProgramLinking.liftProgram
  GreedySelectVertexProgram.program (registers (by decide)) selectStacks)
abbrev updateCall : Code := .call (ProgramLinking.liftProgram
  GreedyQueryUpdateProgram.program (registers (by decide)) updateStacks)

/-- The active driver consumes copies of the three masks and reads the
preserved family and accepted-set masters directly through its port map. -/
abbrev buildActive : Code := .seq (copy Port.accepted 10)
  (.seq (copy Port.rejected 11) (.seq (copy Port.ground 12)
    (.seq activeCall clearWork)))

/-- The runtime mask is encoded into ordered unary vertex records. -/
abbrev buildIndices : Code := .seq (copy Port.active Port.vertices)
  (.seq indicesCall clearWork)

/-- Popcount produces the actual unary active-set cardinality. -/
abbrev countActive : Code := .seq (copy Port.active 0) (.seq countCall clearWork)

/-- Comparison destroys only scratch copies of the threshold and count. -/
abbrev testThreshold : Code := .seq (copy Port.threshold 0) thresholdCall

/-- Start the filtered framed list with its actual terminator bit. -/
abbrev initializePool : Code := .seq (atom (.set 0 false))
  (.seq (atom (.push Port.pool 0)) (atom (.set 3 true)))

abbrev buildPool : Code := .seq (copy Port.family 7)
  (.seq initializePool (.seq filterCall clearWork))

abbrev buildScores : Code := .seq (copy Port.vertices 7)
  (.seq degreeCall clearWork)

/-- This branch contains no abstract score or query instruction: its query
word comes from the degree table, the minimum program and record decoding. -/
abbrev queryRound : Code := .seq clearWork (.seq buildPool (.seq buildScores
  (.seq selectCall (.seq clearWork updateCall))))

/-- The Boolean guard is the bit returned by the measured threshold program.
The final physical cleanup restores all round buffers for the next iteration. -/
abbrev command : Code := .seq buildActive (.seq buildIndices (.seq countActive
  (.seq testThreshold (.seq (.ite 3 queryRound (.base .skip)) finishRound))))

def program := compiled command Port.ground Port.accepted

def loopPorts : SqrtLog.HashSelectProgram.LoopPorts 20 64 where
  value := 18
  present := 19
  counter := Port.fuel
  value_ne_present := by decide

/-- One fixed outer instruction table, with fuel represented by stack bits. -/
def controller := SqrtLog.HashSelectProgram.roundsProgram loopPorts command Port.accepted

def familyWire {m : ℕ} (rows : List (Finset (Fin m))) : List Bool :=
  Encoding.encodeList id (rows.map GreedyColumnSemantics.incidenceRow)

/-- The representation at round boundaries. The fuel word is intentionally
unrestricted and is consumed by the external fixed loop controller. -/
def Represents {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ)
    (st : GreedyContainers.State (Fin m)) (a : Data) : Prop :=
  a.stacks Port.family = familyWire rows ∧
  a.stacks Port.accepted = GreedyActiveProgram.mask st.accepted ∧
  a.stacks Port.rejected = GreedyActiveProgram.mask st.rejected ∧
  a.stacks Port.ground = GreedyActiveProgram.mask ground ∧
  a.stacks Port.target = GreedyActiveProgram.mask target ∧
  a.stacks Port.threshold = Subexp.UnaryCompare.encode (ell * d) ∧
  (∀ j ∈ workStacks ++ roundBuffers, a.stacks j = []) ∧
  a.stacks Port.copyScratch = [] ∧
  (∀ j ∈ workRegisters, a.regs j = false)

/-- The physical copy used in every phase retains its source and is charged
for each bit, including both passes and its return instruction. -/
theorem copy_eval (source destination : Fin 64) (a : Data)
    (hsd : source ≠ destination) (hst : source ≠ Port.copyScratch)
    (htd : Port.copyScratch ≠ destination) (ht : a.stacks Port.copyScratch = []) :
    Eval (copy source destination) (7 * (a.stacks source).length + 5) a
      (SubexpScanPrimitives.afterCopy a source destination 0 1) :=
  SubexpScanPrimitives.copy_eval a source destination Port.copyScratch 0 1
    hsd hst htd (by decide) ht

theorem clearWork_eval (a : Data) :
    Eval clearWork
      (CallWorkspace.clearTime 0 1 workStacks a + workRegisters.length) a
      (CallWorkspace.resetState 0 1 workStacks workRegisters a) :=
  CallWorkspace.reset_eval 0 1 workStacks workRegisters a

theorem finishRound_eval (a : Data) :
    Eval finishRound
      (CallWorkspace.clearTime 0 1 (workStacks ++ roundBuffers) a + workRegisters.length) a
      (CallWorkspace.resetState 0 1 (workStacks ++ roundBuffers) workRegisters a) :=
  CallWorkspace.reset_eval 0 1 (workStacks ++ roundBuffers) workRegisters a

/-- All persistent round ports and the runtime fuel are outside physical
cleanup. Their preservation is a property of the concrete reset program. -/
theorem finishRound_master (a : Data) (j : Fin 64)
    (hj : j ∈ [Port.family, Port.accepted, Port.rejected, Port.ground,
      Port.target, Port.threshold, Port.fuel]) :
    (CallWorkspace.resetState 0 1 (workStacks ++ roundBuffers) workRegisters a).stacks j =
      a.stacks j := by
  rw [CallWorkspace.reset_stack]
  have hn : j ∉ workStacks ++ roundBuffers := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  simp [hn]

theorem finishRound_scratch (a : Data) (j : Fin 64)
    (hj : j ∈ workStacks ++ roundBuffers) :
    (CallWorkspace.resetState 0 1 (workStacks ++ roundBuffers) workRegisters a).stacks j = [] := by
  rw [CallWorkspace.reset_stack]
  simp [hj]

end Sudoku.GreedyRoundProgram
