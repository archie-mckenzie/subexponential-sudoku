import Sudoku.SudokuInputPipelineInitialize
import Sudoku.SudokuInputMasksProgram
import Sudoku.SudokuInputRecordReverse
import Sudoku.SudokuInputCompatibilitySpec

/-! Native board-to-static-family compilation. Every loop, arithmetic call,
copy, record reversal, compatibility test, and final transfer is measured.
Canonical binary weights are a subsequent native attachment stage.
-/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open InputIndices
open SubexpIndexWidthProgram (unary)

private theorem ready_frame {b : ℕ} {board nBinary : List Bool} {d e : Data}
    (hd : Ready b board nBinary d)
    (hf : ∀ j : Fin 40, j ≠ 1 → j ≠ 17 → j ≠ 38 → j ≠ 39 →
      e.stacks j = d.stacks j) : Ready b board nBinary e := by
  obtain ⟨hb, hboard, hbinary, hvalue, hcoords, hrem, hstore⟩ := hd
  refine ⟨(hf 0 (by decide) (by decide) (by decide) (by decide)).trans hb,
    (hf 15 (by decide) (by decide) (by decide) (by decide)).trans hboard,
    (hf 37 (by decide) (by decide) (by decide) (by decide)).trans hbinary,
    hvalue, ?_, ?_, ?_⟩
  · intro i
    exact (hf (SudokuCandidateIteratorProgram.coordinate i)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans (hcoords i)
  · intro i
    exact (hf (SudokuCandidateIteratorProgram.remaining i)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans (hrem i)
  · intro j
    by_cases h1 : j = 1
    · simp [h1]
    by_cases h17 : j = 17
    · simp [h17]
    by_cases h38 : j = 38
    · simp [h38]
    by_cases h39 : j = 39
    · simp [h39]
    rw [hf j h1 h17 h38 h39]
    exact hstore j

theorem records_reverse_length (records : List (List Bool)) :
    (ProgramEncoding.encodeRecords records.reverse).length =
      (ProgramEncoding.encodeRecords records).length := by
  simp [ProgramEncoding.encodeRecords_length, List.map_reverse]

/-- An explicit polynomial bound on actual source instructions. -/
def sourceBudget (b : ℕ) : ℕ :=
  2000 * (b + 1) ^ 8 + 2186 * (b + 1) ^ 10 + 2 +
    10 * (1 + (8 * b ^ 4 + 2) * b ^ 6) +
    (7 * (4 * b ^ 4) + 5) + (2 * (4 * b ^ 4) + 3) +
    (b + 1) ^ 6 * (compatibilityBudget b + 138) + (3 * b ^ 6 + 3) + 1

/-- Complete native preprocessing from the serialized board. Global candidate
positions agree in the full static family and its compatibility mask. Unary
and binary universe sizes are both produced and retained for the backend. -/
theorem program_run {b : ℕ} (board : Board b) :
    ∃ (nBinary : List Bool) (e : Data),
      BitProgram.RunsIn program (sourceBudget b)
        ((StructuredProgram.ioState 0 (boardWire board) : Data).withPC (some program.entry))
        (e.withPC none) ∧
      e.stacks 39 = staticWire b ∧ e.stacks 38 = compatibilityMask board ∧
      e.stacks 17 = unary (4 * b ^ 4) ∧ e.stacks 37 = nBinary ∧
      BinaryArithmetic.toNat nBinary = 4 * b ^ 4 ∧
      nBinary.length ≤ 4 * b ^ 4 + 1 ∧ e.stacks 15 = boardWire board ∧ e.stacks 1 = [] ∧
      Ready b (boardWire board) nBinary e := by
  obtain ⟨ti, nb, a, hi, ha, ha1, ha39, hnbLen, hti⟩ := initialize_eval board
  obtain ⟨tm, f, hm, hsf, htm⟩ := sixMasks_eval b (boardWire board) nb a ha ha1
  have ha0 := ha.1.1
  have ha15 := ha.1.2.1
  have ha17 := ha.2.1
  have ha38 := ha.2.2
  have ha2 : a.stacks 2 = [] := by simpa using ha.1.2.2.2.2.2.2 2
  have ha31 : a.stacks 31 = [] := by simpa using ha.1.2.2.2.2.2.2 31
  let g := pushed 39 false f
  have hpush := push_eval 39 false f
  obtain ⟨tr, h, hr, hsh, htr⟩ := reverseRecords_eval ((allRecords b).reverse) g
    (by simp [g, pushed, hsf])
    (by simp [g, pushed, hsf, ha39])
    (by simp [g, pushed, hsf, ha31])
  have hsh' : h.stacks = Function.update (Function.update a.stacks 1 []) 39 (staticWire b) := by
    rw [hsh]
    funext j
    by_cases hj1 : j = 1
    · subst j; simp
    by_cases hj39 : j = 39
    · subst j; simp [staticWire]
    · simp [g, pushed, hsf, hj1, hj39]
  let k := afterCopy h 38 17 0 1
  have hcopy := copy_eval h 38 17 2 0 1 (by decide) (by decide) (by decide) (by decide)
    (by simp [hsh', ha2])
  let l : Data := ⟨readRegs k.regs 0 1 none, Function.update k.stacks 38 []⟩
  have hclear : Eval (clear 38) (2 * (k.stacks 38).length + 3) k l :=
    .call _ (ListRegisterProgram.clear_run 38 0 1 k.regs k.stacks)
  have hlReady : Ready b (boardWire board) nb l := by
    apply ready_frame ha.1
    intro j h1 h17 h38 h39
    simp [l, k, afterCopy, StackRoutines.copyStacks, hsh', h1, h17, h38, h39]
  have hl17 : l.stacks 17 = unary (4 * b ^ 4) := by
    simp [l, k, afterCopy, StackRoutines.copyStacks, hsh', ha17, ha38, unary]
  have hl38 : l.stacks 38 = [] := by simp [l]
  have hl39 : l.stacks 39 = staticWire b := by
    simp [l, k, afterCopy, StackRoutines.copyStacks, hsh']
  have hl1 : l.stacks 1 = [] := by
    simp [l, k, afterCopy, StackRoutines.copyStacks, hsh']
  obtain ⟨tc, m, hc, hsm, htc⟩ := sixCompatibility_eval board nb (staticWire b) l
    ⟨hlReady, hl17, hl38, hl39⟩ hl1
  let out := afterTransfer m 1 38 0 1
  have htransfer := transfer_eval m 1 38 0 1 (by decide) (by decide)
  have hoReady : Ready b (boardWire board) nb out := by
    apply ready_frame hlReady
    intro j h1 h17 h38 h39
    simp [out, afterTransfer, StackRoutines.transferStacks, hsm, h1, h38]
  have ho39 : out.stacks 39 = staticWire b := by
    simp [out, afterTransfer, StackRoutines.transferStacks, hsm, hl39]
  have ho38 : out.stacks 38 = compatibilityMask board := by
    simp [out, afterTransfer, StackRoutines.transferStacks, hsm, hl38]
  have ho17 : out.stacks 17 = unary (4 * b ^ 4) := by
    simp [out, afterTransfer, StackRoutines.transferStacks, hsm, hl17]
  have ho1 : out.stacks 1 = [] := by
    simp [out, afterTransfer, StackRoutines.transferStacks]
  have hall := hi.seq (hm.seq (hpush.seq (hr.seq (hcopy.seq
    (hclear.seq (hc.seq (htransfer.seq (.base (.skip out)))))))))
  have htrace := compiled_halt_trace hall 0 39
  change Trace program _ _ _ at htrace
  refine ⟨nb, out, ⟨_, ?_, htrace⟩, ho39, ho38, ho17, hoReady.2.2.1,
    hoReady.2.2.2.1, hnbLen.trans (Nat.le_succ _), hoReady.2.1, ho1, hoReady⟩
  have hrec : (ProgramEncoding.encodeRecords ((allRecords b).reverse)).length ≤
      1 + (8 * b ^ 4 + 2) * b ^ 6 := by
    rw [records_reverse_length]
    exact staticWire_length_le b
  have hrCost := htr.trans (Nat.mul_le_mul_left 10 hrec)
  have hwidth1 : (h.stacks 38).length = 4 * b ^ 4 := by simp [hsh', ha38, unary]
  have hwidth2 : (k.stacks 38).length = 4 * b ^ 4 := by
    simp [k, afterCopy, StackRoutines.copyStacks, hsh', ha38, unary]
  have hcompat : (m.stacks 1).length = b ^ 6 := by simp [hsm]
  unfold sourceBudget
  rw [hwidth1, hwidth2, hcompat]
  omega

/-- The fixed source compiler supplies one fixed primitive implementation,
with a constant independent of the Sudoku width and board contents. -/
theorem program_primitive {b : ℕ} (board : Board b) :
    ∃ (nBinary : List Bool) (e : Data),
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * sourceBudget b)
        (primitiveCfg program
          ((StructuredProgram.ioState 0 (boardWire board) : Data).withPC (some program.entry)))
        (primitiveCfg program (e.withPC none)) ∧
      e.stacks 39 = staticWire b ∧ e.stacks 38 = compatibilityMask board ∧
      e.stacks 17 = unary (4 * b ^ 4) ∧ e.stacks 37 = nBinary ∧
      BinaryArithmetic.toNat nBinary = 4 * b ^ 4 ∧
      nBinary.length ≤ 4 * b ^ 4 + 1 ∧ e.stacks 15 = boardWire board ∧ e.stacks 1 = [] ∧
      Ready b (boardWire board) nBinary e := by
  obtain ⟨nb, e, hrun, h39, h38, h17, h37, hv, hlen, h15, h1, hready⟩ := program_run board
  exact ⟨nb, e, primitive_execution program hrun, h39, h38, h17, h37, hv, hlen, h15, h1, hready⟩

/-- A plain polynomial envelope in block width, hence also in the number of
cells. This bounds executed instructions, not merely output representation. -/
theorem sourceBudget_le (b : ℕ) : sourceBudget b ≤ 100000 * (b + 1) ^ 14 := by
  unfold sourceBudget compatibilityBudget
  ring_nf
  omega


/-- The executed preprocessing cost is polynomial in the actual number of
cells, uniformly over every board with that block width. -/
theorem sourceBudget_cells (b : ℕ) : sourceBudget b ≤ 100000 * (b ^ 4 + 1) ^ 14 := by
  apply (sourceBudget_le b).trans
  gcongr
  exact Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) b

end Sudoku.SudokuInputPipelineProgram
