import OAI.Algorithms.SubexponentialSAT.SubexpGuardProgram

/-!
# An actual binary test for the finite-size fallback

The supplied words encode the schedule values `n` and `4*ell`. The fixed
comparator consumes them and a paid Boolean negation produces the branch bit
`4*ell ≤ n`. Producing those words remains part of the schedule frontend.
-/

namespace Sudoku.GreedySmallSizeGuardProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 8 2

def data (regs : Fin 8 → Bool) (nWord fourEllWord : List Bool) : Data :=
  ⟨regs, SubexpGuardProgram.Compare.operandStacks nWord fourEllWord⟩

def command : Cmd 8 2 :=
  .seq (.call SubexpGuardProgram.Compare.program) (.base (.atom (.bnot 0 0)))

abbrev program := compiled command 0 1

theorem command_eval (regs : Fin 8 → Bool) (nWord fourEllWord : List Bool) :
    ∃ rf : Fin 8 → Bool,
      Eval command (10 * max nWord.length fourEllWord.length + 7)
        (data regs nWord fourEllWord) (data rf [] []) ∧
      rf 0 = decide (BinaryArithmetic.toNat fourEllWord ≤ BinaryArithmetic.toNat nWord) := by
  obtain ⟨rf, ht, hvalue⟩ := SubexpGuardProgram.Compare.run regs nWord fourEllWord
  have he : Eval (.call SubexpGuardProgram.Compare.program)
      (10 * max nWord.length fourEllWord.length + 6)
      (data regs nWord fourEllWord) (data rf [] []) := .call _ ht
  have hn := Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.bnot 0 0)
    (data rf [] []))
  refine ⟨Function.update rf 0 (!(rf 0)), ?_, ?_⟩
  · have h := he.seq hn
    simpa [command, data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
      Nat.add_assoc] using h
  · simp only [Function.update_same]
    cases hb : rf 0 with
    | false =>
      have hnot : ¬ BinaryArithmetic.toNat nWord < BinaryArithmetic.toNat fourEllWord := by
        intro h
        have htrue := hvalue.mpr h
        simp [hb] at htrue
      simp [Nat.le_of_not_gt hnot]
    | true =>
      have hlt := hvalue.mp hb
      simp [Nat.not_le.mpr hlt]

/-- Every source instruction, including the final halt, is counted. -/
theorem guard_trace (regs : Fin 8 → Bool) (nWord fourEllWord : List Bool) :
    ∃ rf : Fin 8 → Bool,
      Trace program (10 * max nWord.length fourEllWord.length + 8)
        ((data regs nWord fourEllWord).withPC (some program.entry))
        ((data rf [] []).withPC none) ∧
      rf 0 = decide (BinaryArithmetic.toNat fourEllWord ≤ BinaryArithmetic.toNat nWord) := by
  obtain ⟨rf, he, hout⟩ := command_eval regs nWord fourEllWord
  exact ⟨rf, by simpa [Nat.add_assoc] using compiled_halt_trace he 0 1, hout⟩

theorem schedule_guard_trace (regs : Fin 8 → Bool) (nWord fourEllWord : List Bool)
    (n ell : ℕ) (hn : BinaryArithmetic.toNat nWord = n)
    (hell : BinaryArithmetic.toNat fourEllWord = 4 * ell) :
    ∃ rf : Fin 8 → Bool,
      Trace program (10 * max nWord.length fourEllWord.length + 8)
        ((data regs nWord fourEllWord).withPC (some program.entry))
        ((data rf [] []).withPC none) ∧ rf 0 = decide (4 * ell ≤ n) := by
  simpa only [hn, hell] using guard_trace regs nWord fourEllWord

end Sudoku.GreedySmallSizeGuardProgram
