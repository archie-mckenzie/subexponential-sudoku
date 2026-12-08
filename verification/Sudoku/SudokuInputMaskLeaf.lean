import Sudoku.SudokuInputPipelineArithmetic
import Sudoku.SudokuInputNativeMaskCall

/-! The actual seven-stage native mask leaf: width copy, four coordinate
projections, unary mask construction, and framed record emission. -/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SubexpIndexWidthProgram (unary)

def maskCopiedWidth (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 38 16 d.stacks⟩

theorem mask_copyWidth_eval (d : Data) (h2 : d.stacks 2 = []) :
    Eval (copy 38 16 2) (7 * (d.stacks 38).length + 5) d (maskCopiedWidth d) :=
  .call _ (ListRegisterProgram.copy_run 38 16 2 0 1 (by decide) (by decide)
    (by decide) (by decide) d.regs d.stacks h2)

/-- The complete leaf preserves all board, dimension, loop-counter, and
coordinate words. Only the output record stream changes. -/
theorem maskLeaf_eval {b : ℕ} (candidate : Candidate b) (d : Data)
    (hb : d.stacks 0 = unary b) (hwidth : d.stacks 38 = unary (4 * b ^ 4))
    (h2 : d.stacks 2 = [])
    (h3 : d.stacks 3 = unary candidate.1.1.1.val)
    (h4 : d.stacks 4 = unary candidate.1.1.2.val)
    (h5 : d.stacks 5 = unary candidate.1.2.1.val)
    (h6 : d.stacks 6 = unary candidate.1.2.2.val)
    (h7 : d.stacks 7 = unary candidate.2.1.val)
    (h8 : d.stacks 8 = unary candidate.2.2.val)
    (hfree : ∀ j : Fin 40, 16 ≤ j.val → j.val ≤ 36 → d.stacks j = []) :
    ∃ t out, Eval maskLeaf t d out ∧
      out.stacks = Function.update d.stacks 1
        (DPRecordEmitProgram.record (InputIndices.mask candidate) ++ d.stacks 1) ∧
      t ≤ 2048 * (b + 1) ^ 4 := by
  have h16 := hfree 16 (by decide) (by decide)
  have h17 := hfree 17 (by decide) (by decide)
  have h18 := hfree 18 (by decide) (by decide)
  have h19 := hfree 19 (by decide) (by decide)
  have h20 := hfree 20 (by decide) (by decide)
  have h30 := hfree 30 (by decide) (by decide)
  have h34 := hfree 34 (by decide) (by decide)
  have h35 := hfree 35 (by decide) (by decide)
  have h36 := hfree 36 (by decide) (by decide)
  let f := maskCopiedWidth d
  have hf : f.stacks = Function.update d.stacks 16 (unary (4 * b ^ 4)) := by
    funext j
    simp [f, maskCopiedWidth, StackRoutines.copyStacks, hwidth, h16]
  have hc := mask_copyWidth_eval d h2
  simp only [hwidth, unary, List.length_replicate] at hc
  obtain ⟨t₀, e₀, he₀, hs₀, _, ht₀⟩ := pack_eval 17 0 b ![3, 4, 5, 6]
    ![candidate.1.1.1.val, candidate.1.1.2.val, candidate.1.2.1.val, candidate.1.2.2.val]
    f (by decide) (by simpa [hf] using h17) (by simpa [hf] using hb)
    (by simpa [hf] using h34) (by simpa [hf] using h35) (by simpa [hf] using h36)
    (by intro i; fin_cases i <;> simp [hf, h3, h4, h5, h6])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hs₀ ht₀
  rw [← InputIndices.cell_requirement_horner candidate] at hs₀
  obtain ⟨t₁, e₁, he₁, hs₁, _, ht₁⟩ := pack_eval 18 1 b ![3, 4, 7, 8]
    ![candidate.1.1.1.val, candidate.1.1.2.val, candidate.2.1.val, candidate.2.2.val]
    e₀ (by decide) (by simpa [hs₀, hf] using h18) (by simpa [hs₀, hf] using hb)
    (by simpa [hs₀, hf] using h34) (by simpa [hs₀, hf] using h35)
    (by simpa [hs₀, hf] using h36)
    (by intro i; fin_cases i <;> simp [hs₀, hf, h3, h4, h7, h8])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hs₁ ht₁
  rw [← InputIndices.row_requirement_horner candidate] at hs₁
  obtain ⟨t₂, e₂, he₂, hs₂, _, ht₂⟩ := pack_eval 19 2 b ![5, 6, 7, 8]
    ![candidate.1.2.1.val, candidate.1.2.2.val, candidate.2.1.val, candidate.2.2.val]
    e₁ (by decide) (by simpa [hs₁, hs₀, hf] using h19)
    (by simpa [hs₁, hs₀, hf] using hb) (by simpa [hs₁, hs₀, hf] using h34)
    (by simpa [hs₁, hs₀, hf] using h35) (by simpa [hs₁, hs₀, hf] using h36)
    (by intro i; fin_cases i <;> simp [hs₁, hs₀, hf, h5, h6, h7, h8])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hs₂ ht₂
  rw [← InputIndices.col_requirement_horner candidate] at hs₂
  obtain ⟨t₃, e₃, he₃, hs₃, _, ht₃⟩ := pack_eval 20 3 b ![3, 5, 7, 8]
    ![candidate.1.1.1.val, candidate.1.2.1.val, candidate.2.1.val, candidate.2.2.val]
    e₂ (by decide) (by simpa [hs₂, hs₁, hs₀, hf] using h20)
    (by simpa [hs₂, hs₁, hs₀, hf] using hb) (by simpa [hs₂, hs₁, hs₀, hf] using h34)
    (by simpa [hs₂, hs₁, hs₀, hf] using h35) (by simpa [hs₂, hs₁, hs₀, hf] using h36)
    (by intro i; fin_cases i <;> simp [hs₂, hs₁, hs₀, hf, h3, h5, h7, h8])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hs₃ ht₃
  rw [← InputIndices.block_requirement_horner candidate] at hs₃
  have hprepared : e₃.stacks = preparedMaskStacks candidate d.stacks := by
    simp only [hs₃, hs₂, hs₁, hs₀, hf, preparedMaskStacks,
      SubexpIndexWidthProgram.unary, UnaryScopeMaskProgram.unary]
  obtain ⟨tm, m, hm, hsm, htm⟩ := nativeMask_eval candidate d e₃ hprepared
    (fun j hjlo hjhi => hfree j (by omega) (by omega))
  obtain ⟨out, hout, hsout, _⟩ := DPRecordEmitProgram.emit_lifted_eval reg3
    (![29, 16, 1, 30] : Fin 4 → Fin 40) (by decide) (by decide) m
    (by simpa [hsm] using h30)
  have hout' : Eval emitMask (8 * (4 * b ^ 4) + 11) m out := by
    simpa [emitMask, hsm] using hout
  have hfinal : out.stacks = Function.update d.stacks 1
      (DPRecordEmitProgram.record (InputIndices.mask candidate) ++ d.stacks 1) := by
    funext j
    rw [hsout, hsm]
    by_cases hj1 : j = 1
    · subst j
      simp
    · by_cases hj16 : j = 16
      · subst j
        simp [h16]
      · simp [hj1, hj16]
  have heval := hc.seq (he₀.seq (he₁.seq (he₂.seq (he₃.seq
    (hm.seq (hout'.seq (Eval.base (StructuredProgram.Eval.skip out))))))))
  refine ⟨7 * (4 * b ^ 4) + 5 +
    (t₀ + (t₁ + (t₂ + (t₃ + (tm + (8 * (4 * b ^ 4) + 11 + 0)))))),
    out, ?_, hfinal, ?_⟩
  · simpa [maskLeaf, seq] using heval
  · have hp : 0 < (b + 1) ^ 4 := by positivity
    have hb4 : b ^ 4 ≤ (b + 1) ^ 4 := by gcongr; omega
    have hcost₀ := SudokuScopeArithmeticProgram.cost_le b 0
      candidate.1.1.1.val candidate.1.1.2.val candidate.1.2.1.val candidate.1.2.2.val
      (by decide) candidate.1.1.1.isLt.le candidate.1.1.2.isLt.le
      candidate.1.2.1.isLt.le candidate.1.2.2.isLt.le
    have hcost₁ := SudokuScopeArithmeticProgram.cost_le b 1
      candidate.1.1.1.val candidate.1.1.2.val candidate.2.1.val candidate.2.2.val
      (by decide) candidate.1.1.1.isLt.le candidate.1.1.2.isLt.le
      candidate.2.1.isLt.le candidate.2.2.isLt.le
    have hcost₂ := SudokuScopeArithmeticProgram.cost_le b 2
      candidate.1.2.1.val candidate.1.2.2.val candidate.2.1.val candidate.2.2.val
      (by decide) candidate.1.2.1.isLt.le candidate.1.2.2.isLt.le
      candidate.2.1.isLt.le candidate.2.2.isLt.le
    have hcost₃ := SudokuScopeArithmeticProgram.cost_le b 3
      candidate.1.1.1.val candidate.1.2.1.val candidate.2.1.val candidate.2.2.val
      (by decide) candidate.1.1.1.isLt.le candidate.1.2.1.isLt.le
      candidate.2.1.isLt.le candidate.2.2.isLt.le
    omega

end Sudoku.SudokuInputPipelineProgram
