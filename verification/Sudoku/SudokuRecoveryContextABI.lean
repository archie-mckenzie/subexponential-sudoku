import Sudoku.SudokuRecoveryInputProgram
import Sudoku.OuterPreprocessingProgram
import Sudoku.SudokuStaticFamily

/-! Exact byte agreement between the physically prepared recovery context
and the native Set Cover decision backend, for every membership mask. -/

namespace Sudoku.SudokuRecoveryContextABI

open OAI.Algorithms.SubexponentialSAT

@[simp] theorem indexed_mask (b : ℕ) (i : Fin (b ^ 6)) :
    InputIndices.mask ((InputIndices.candidateEquiv b).symm i) =
      SmallCoverDPFamilySemantics.mask (InputIndices.indexedEdge b i) := by
  simp only [InputIndices.mask, SmallCoverDPFamilySemantics.mask, PreprocessingBits.mask,
    InputIndices.indexedEdge, List.ofFn_eq_map, List.mem_toFinset, id_eq]

/-- The physically emitted binary weights and edge bits are exactly the
canonical-weight table expected by the native container procedure. -/
theorem weightedWire_eq_weighted (b : ℕ) :
    SudokuWeightedInputProgram.weightedWire b =
      OuterPreprocessingProgram.weighted (InputIndices.indexedEdge b) := by
  rw [SudokuWeightedInputProgram.weightedWire_canonical]
  unfold OuterPreprocessingProgram.weighted SmallCoverDPFamilySemantics.records
  rw [List.ofFn_eq_map]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [indexed_mask]

/-- No reserialization or unproved representation cast occurs when a recovery
query appends its runtime membership word to the immutable context. -/
theorem context_append_mask (b : ℕ) (nBinary mask : List Bool) :
    SudokuRecoveryInputProgram.context b nBinary ++ mask =
      OuterPreprocessingProgram.input nBinary
        (Encoding.encodeList id (InputIndices.allRecords b))
        (OuterPreprocessingProgram.weighted (InputIndices.indexedEdge b)) mask := by
  simp [SudokuRecoveryInputProgram.context, SudokuContextProgram.context,
    OuterPreprocessingProgram.input, OuterPreprocessingParser.input,
    InputIndices.staticWire, ProgramEncoding.encodeRecords,
    weightedWire_eq_weighted, List.append_assoc]

end Sudoku.SudokuRecoveryContextABI
