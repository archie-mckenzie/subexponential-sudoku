import Sudoku.Digits.Batch.Total
import Sudoku.Offset.RefinedRawInterface
import Sudoku.Offset.PackedExceptionSchedule
import Sudoku.Offset.SimplexRateTarget
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! The remaining single-mask task in terms of actual traces of one fixed
bit program. A physical container word stores the candidate bits in reverse
order. The program below also provides an adapter for ordinary forward masks. -/
namespace Sudoku.Frontier.OffsetFinal
open Filter OAI.Algorithms.SubexponentialSAT BitProgram
open LeafRateDigitRecords (indices)
open PackedExceptionSchedule (ell degree)
open NativeSudokuDecision (answer)
open DigitBatch (HeadRun HeadTotal WordRun)

def capacity (b : ℕ) := 2 * ell (4*b^4) * degree (4*b^4)

/-- Only the sparse records require the improved time estimate. The totality
clause includes all fallback sizes, in particular the zero-length word. -/
structure Tester where
  r : ℕ
  s : ℕ
  l : ℕ
  program : Program r s l
  bound : ℕ → ℕ
  growth : DigitBatchRate.Majorized SimplexRate.target (fun b => (bound b:ℝ))
  source : ∀ b (w : List Bool), w.length = b^6 →
    (4*ell (4*b^4) ≤ 4*b^4 → (indices b w).card < capacity b) →
    HeadTotal program w (answer b w.reverse)
  timed : ∀ᶠ b : ℕ in atTop, ∀ (w : List Bool), w.length = b^6 →
    (indices b w).card < capacity b → HeadRun program w (answer b w.reverse) (bound b:ℝ)

/-- A two-stack transducer restores an individual record to its original
orientation after the framed-list program has reversed it. -/
abbrev flipProgram := StackRoutines.transferProgram (0 : Fin 2) 1 (0 : Fin 2) 1

theorem flip_run (w : List Bool) :
    WordRun flipProgram w w.reverse ((3*w.length+3:ℕ):ℝ) := by
  let i := initial flipProgram w
  have ht := ListRegisterProgram.transfer_run (0 : Fin 2) 1 (0 : Fin 2) 1 (by decide)
    (by decide) i.regs i.stacks
  refine ⟨3*w.length+3, ⟨readRegs i.regs 0 1 none,
    StackRoutines.transferStacks 0 1 i.stacks⟩, ht, ?_, le_rfl⟩
  change StackRoutines.transferStacks 0 1 i.stacks 1 = w.reverse
  rw [StackRoutines.transferStacks_dst]
  exact List.append_nil _

theorem restore {b : ℕ} {w : List Bool} (h : w.length = b^6) :
    WordRun flipProgram w.reverse w ((6*(b+1)^6:ℕ):ℝ) := by
  have hr := flip_run w.reverse
  rw [List.reverse_reverse, List.length_reverse, h] at hr
  apply hr.mono
  apply Nat.cast_le.mpr
  have h₁ := Nat.pow_le_pow_left (show b ≤ b+1 by omega) 6
  have h₂ := Nat.one_le_pow 6 (b+1) (Nat.succ_pos b)
  omega

end Sudoku.Frontier.OffsetFinal
