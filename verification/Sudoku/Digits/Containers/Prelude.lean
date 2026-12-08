import Sudoku.Digits.Containers.ParameterStage
import Sudoku.Digits.Containers.OuterSpec

/-! Parse the immutable Sudoku query fields, then compute the parameter bank and
the large-instance guard from the parsed binary header. -/

namespace Sudoku.Frontier.RawPrelude

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

variable {l : ℕ}

abbrev command (p : Program 8 25 l) : Code :=
  .seq OuterPreprocessingParser.command (RawParameterStage.command p)

/-- The parser and parameter program share the actual state at their
boundary. The output includes the preserved fields and all loop counters. -/
theorem correct (p : Program 8 25 l) (hport : p.inputStack = 0)
    {ell degree : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (hs : RawParameterStage.Source p ell degree T) :
    RawOuter.PreludeSpec ell degree (RawParameterStage.bound T)
      (fun n L => L + T n L) (command p) := by
  intro size masks weighted retained
  obtain ⟨regs, hp, hr⟩ :=
    OuterPreprocessingParser.command_initial size masks weighted retained
  let a := OuterPreprocessingParser.preparedData regs size masks weighted retained
  have ha : OuterParameterStage.Ready a :=
    OuterPreprocessingPrelude.parser_ready regs size masks weighted retained hr
  have hsize : a.stacks Port.size = size := by
    simp [a, OuterPreprocessingParser.preparedData, OuterPreprocessingParser.prepared,
      Port.input, Port.size, Port.globalMasks, Port.globalWeighted, Port.retained]
  obtain ⟨t, b, d, he, ht, hd⟩ := RawParameterStage.command_eval p hport hs a ha
  refine ⟨_, b, hp.seq he, Nat.add_le_add_left (by simpa only [hsize] using ht) _, ?_⟩
  have hres : RawUnary.Result (BinaryArithmetic.toNat size) (ell (BinaryArithmetic.toNat size))
      (degree (BinaryArithmetic.toNat size)) d := by simpa only [hsize] using hd.parameters
  refine ⟨hd.core, ?_, hd.highStacks, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hsize] using hd.large
  · exact (hd.bank 22).trans hres.universe
  · exact (hd.bank 24).trans hres.quota
  · exact (hd.bank 23).trans hres.ellBudget
  · exact (congrArg BinaryArithmetic.toNat (hd.bank 6)).trans hres.binaryEll
  · exact (congrArg BinaryArithmetic.toNat (hd.bank 10)).trans hres.binaryDegree
  · intro i
    rw [hd.bank i]
    have hx : (d.stacks i).length ≤ stackBits d.stacks :=
      Finset.single_le_sum (f := fun j : Fin 25 => (d.stacks j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hx.trans (by simpa only [hsize] using hd.storage)

end Sudoku.Frontier.RawPrelude
