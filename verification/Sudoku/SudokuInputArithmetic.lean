import Sudoku.SudokuInputIndices

/-! The four Sudoku projections are fixed Horner expressions in the six
coordinate digits. Each multiplication and addition can therefore use the
same native unary multiply-add program with different fixed input ports. -/

namespace Sudoku.InputIndices

/-- Four radix-`b` digits following one requirement-class tag. -/
def pack4 (b tag a₀ a₁ a₂ a₃ : ℕ) : ℕ :=
  (((tag * b + a₀) * b + a₁) * b + a₂) * b + a₃

theorem cell_requirement_horner {b : ℕ} (e : Candidate b) :
    (requirementEquiv b (.cell e.1)).val =
      pack4 b 0 e.1.1.1.val e.1.1.2.val e.1.2.1.val e.1.2.2.val := by
  simp [pack4]
  ring

theorem row_requirement_horner {b : ℕ} (e : Candidate b) :
    (requirementEquiv b (.rowSymbol e.1.1 e.2)).val =
      pack4 b 1 e.1.1.1.val e.1.1.2.val e.2.1.val e.2.2.val := by
  simp [pack4]
  ring

theorem col_requirement_horner {b : ℕ} (e : Candidate b) :
    (requirementEquiv b (.colSymbol e.1.2 e.2)).val =
      pack4 b 2 e.1.2.1.val e.1.2.2.val e.2.1.val e.2.2.val := by
  simp [pack4]
  ring

theorem block_requirement_horner {b : ℕ} (e : Candidate b) :
    (requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).val =
      pack4 b 3 e.1.1.1.val e.1.2.1.val e.2.1.val e.2.2.val := by
  simp [pack4, blockOf]
  ring

/-- Stable candidate rank is the six-digit radix number. -/
theorem candidate_rank_horner {b : ℕ} (e : Candidate b) :
    (candidateEquiv b e).val =
      (pack4 b 0 e.1.1.1.val e.1.1.2.val e.1.2.1.val e.1.2.2.val * b +
        e.2.1.val) * b + e.2.2.val := by
  simp [pack4]
  ring

end Sudoku.InputIndices
