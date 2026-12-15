import OAI.Algorithms.SubexponentialSAT.SubexpParameterProgram

/-! A clean binary half-logarithm for the generalized digit parameter. The source
logarithm handles padded inputs. A low-bit pop divides its result by two. -/

namespace Sudoku.Frontier.DigitParamScaleHalf

open OAI.Algorithms.SubexponentialSAT
open BitProgram SubexpParameterProgram

private def shiftOps : List (StructuredProgram.Atom 3 3) :=
  [.pop 0 0 1, .set 0 false, .set 1 false]

private abbrev shiftProgram := StructuredProgram.compiled (atoms shiftOps) 0 0

private theorem shift_trace (xs : List Bool) :
    Trace shiftProgram 4 (initial shiftProgram xs) (terminal shiftProgram xs.tail) := by
  have he := atoms_eval shiftOps (StructuredProgram.ioState (r := 3) 0 xs)
  have eq : runAtoms shiftOps (StructuredProgram.ioState 0 xs) =
      StructuredProgram.ioState 0 xs.tail := by
    simp [runAtoms, shiftOps, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.ioState, execInstr, readRegs]
    constructor <;> funext i <;> fin_cases i <;> simp
  rw [eq] at he
  exact StructuredProgram.compiled_io_trace 0 0 he

abbrev program : Program 3 3 28 := ProgramLinking.link logProgram shiftProgram

theorem correct (xs : List Bool) :
    ∃ word, BinaryArithmetic.toNat word = Nat.log2 (BinaryArithmetic.toNat xs) / 2 ∧
      word.length ≤ xs.length ∧ BinaryArithmetic.toNat word ≤ xs.length ∧
      RunsIn program (logBound xs.length + 4) (initial program xs) (terminal program word) := by
  obtain ⟨mid, hv, hl, hr⟩ := log_correct xs
  have hhalf : BinaryArithmetic.toNat mid.tail = Nat.log2 (BinaryArithmetic.toNat xs) / 2 := by
    rw [← value_eq_toNat, value_tail, hv, value_eq_toNat]
  have hlog : Nat.log2 (BinaryArithmetic.toNat xs) ≤ xs.length := by
    rw [← value_eq_toNat, ← trimTail_reverse_length]
    simpa using trimTail_length_le xs.reverse
  refine ⟨mid.tail, hhalf, ?_, by omega, ?_⟩
  · simpa only [List.length_tail] using (Nat.sub_le mid.length 1).trans hl
  · exact link_io_runs logProgram shiftProgram rfl xs mid mid.tail hr
      ⟨4, le_rfl, shift_trace mid⟩

end Sudoku.Frontier.DigitParamScaleHalf
