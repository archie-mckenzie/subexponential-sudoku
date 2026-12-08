import Sudoku.Digits.Batch.Core
import Sudoku.Digits.Batch.Framer

/-! The full decision linker consumes a raw query. Its first program produces the
original container list. Its second program physically reframes those records,
then calls the finite digit encoder and SAT solver on each visited mask. -/
namespace Sudoku.Frontier.DigitBatch

open OAI.Algorithms.SubexponentialSAT BitProgram
open SATBatchController

variable {ro so lo re se le₀ rs ss ls : ℕ}

abbrev program (outer : Program ro so lo) (encoder : Program re se le₀) (sat : Program rs ss ls) :=
  BitProgramPipeline.program outer (BitProgramPipeline.program DigitBatchFramer.program
    (SATBatchController.program (BitProgramPipeline.program encoder sat)))

/-- Constant of the three finite programs, independent of input size and list length. -/
def overhead (ro so re se rs ss : ℕ) : ℕ := 10000*(ro+so+re+se+rs+ss+1)

private theorem cost_le (ro so re se rs ss : ℕ) (I N m O E S : ℝ)
    (hi : 0 ≤ I) (hn : 0 ≤ N) (hm : 0 ≤ m) (ho : 0 ≤ O) (he : 0 ≤ E) (hs : 0 ≤ S) :
    linkBound ro so I O (linkBound 2 2 (1+(2*m+2)*N) ((5*m+6)*N+3)
      (N * recordCost (re+rs+2) (se+ss+2) m (linkBound re se m E S) + 9)) ≤
    (overhead ro so re se rs ss : ℝ) * (1+O+I+(N+1)*(1+m+E+S)) := by
  apply sub_nonneg.mp
  unfold linkBound recordCost overhead
  push_cast
  ring_nf
  positivity

/-- Every quantity in the output budget is paid in bit-program instructions.
The physical records can repeat or be empty. Each encoder is run on the
forward mask while `wire` and `ans` are indexed by original physical records. -/
theorem source_trace (outer : Program ro so lo) (encoder : Program re se le₀)
    (sat : Program rs ss ls) (input : Word) (ws : List Word) (wire : Word → Word)
    (ans : Word → Bool) (m : ℕ) (O E S : ℝ) (hO : 0 ≤ O) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hlen : ∀ w ∈ ws, w.length = m) (ho : WordRun outer input (ProgramEncoding.encodeRecords ws) O)
    (he : ∀ w ∈ ws, WordRun encoder w.reverse (wire w) E)
    (hs : ∀ w ∈ ws, HeadRun sat (wire w) (ans w) S) :
    WordRun (program outer encoder sat) input [ws.any ans]
      ((overhead ro so re se rs ss : ℝ) *
        (1+O+input.length+(ws.length+1 : ℝ)*(1+(m : ℝ)+E+S))) := by
  have leaf w (hw : w ∈ ws) : HeadRun (BitProgramPipeline.program encoder sat) w.reverse (ans w)
      (linkBound re se m E S) := by
    simpa only [List.length_reverse, hlen w hw] using link_head encoder sat (he w hw) (hs w hw)
  have hb := batch_source (BitProgramPipeline.program encoder sat) ws ans m _ hlen leaf
  have hf : WordRun DigitBatchFramer.program (ProgramEncoding.encodeRecords ws)
      (wireWords (ws.reverse.map List.reverse)) (((5*(m:ℝ)+6)*ws.length+3)) := by
    obtain ⟨final,ht,hout⟩ := DigitBatchFramer.source_trace ws
    refine ⟨_,final,ht,hout,?_⟩
    exact_mod_cast (DigitBatchFramer.budget_uniform ws m hlen).le
  have hmiddle := link_word DigitBatchFramer.program _ hf hb
  have hinput : ((ProgramEncoding.encodeRecords ws).length : ℝ) ≤ 1+(2*(m:ℝ)+2)*ws.length := by
    exact_mod_cast ProgramEncoding.encodeRecords_length_le ws m (fun w hw => (hlen w hw).le)
  apply (link_word outer _ ho hmiddle).mono
  apply le_trans _ (cost_le ro so re se rs ss input.length ws.length m O E S
    (by positivity) (by positivity) (by positivity) hO hE hS)
  unfold linkBound
  gcongr

end Sudoku.Frontier.DigitBatch
