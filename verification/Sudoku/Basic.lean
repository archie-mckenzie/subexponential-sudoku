import Mathlib

/-! Generalized Sudoku with `b × b` blocks and `b²` symbols. Coordinates are
pairs, so the block containing a cell is represented without division. -/

namespace Sudoku

abbrev Coord (b : ℕ) := Fin b × Fin b
abbrev Row (b : ℕ) := Coord b
abbrev Col (b : ℕ) := Coord b
abbrev Symbol (b : ℕ) := Coord b
abbrev Cell (b : ℕ) := Row b × Col b
abbrev Board (b : ℕ) := Cell b → Option (Symbol b)
abbrev Completion (b : ℕ) := Cell b → Symbol b
abbrev Candidate (b : ℕ) := Cell b × Symbol b

def blockOf {b : ℕ} (cell : Cell b) : Coord b := (cell.1.1, cell.2.1)

def blockCell {b : ℕ} (block offset : Coord b) : Cell b :=
  ((block.1, offset.1), (block.2, offset.2))

def offsetOf {b : ℕ} (cell : Cell b) : Coord b := (cell.1.2, cell.2.2)

@[simp] theorem blockOf_blockCell {b : ℕ} (block offset : Coord b) :
    blockOf (blockCell block offset) = block := by cases block; rfl

@[simp] theorem offsetOf_blockCell {b : ℕ} (block offset : Coord b) :
    offsetOf (blockCell block offset) = offset := by cases offset; rfl

@[simp] theorem blockCell_blockOf_offsetOf {b : ℕ} (cell : Cell b) :
    blockCell (blockOf cell) (offsetOf cell) = cell := by
  rcases cell with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rfl

/-- A completed grid preserves clues and uses each symbol exactly once in
each row, column, and block. This definition does not mention exact covers. -/
def IsSolution {b : ℕ} (board : Board b) (f : Completion b) : Prop :=
  (∀ cell s, board cell = some s → f cell = s) ∧
  (∀ r s, ∃! c, f (r, c) = s) ∧
  (∀ c s, ∃! r, f (r, c) = s) ∧
  (∀ block s, ∃! offset, f (blockCell block offset) = s)

abbrev Solutions {b : ℕ} (board : Board b) := {f : Completion b // IsSolution board f}

/-- The four disjoint classes of exact-cover requirements. -/
inductive Requirement (b : ℕ) where
  | cell : Cell b → Requirement b
  | rowSymbol : Row b → Symbol b → Requirement b
  | colSymbol : Col b → Symbol b → Requirement b
  | blockSymbol : Coord b → Symbol b → Requirement b
  deriving DecidableEq, Fintype

def candidateEdge {b : ℕ} (a : Candidate b) : Finset (Requirement b) :=
  { .cell a.1, .rowSymbol a.1.1 a.2, .colSymbol a.1.2 a.2,
    .blockSymbol (blockOf a.1) a.2 }

@[simp] theorem candidateEdge_card {b : ℕ} (a : Candidate b) :
    (candidateEdge a).card = 4 := by simp [candidateEdge]

@[simp] theorem cell_mem_candidateEdge {b : ℕ} (cell : Cell b) (a : Candidate b) :
    Requirement.cell cell ∈ candidateEdge a ↔ cell = a.1 := by
  simp [candidateEdge]

@[simp] theorem rowSymbol_mem_candidateEdge {b : ℕ} (r : Row b) (s : Symbol b)
    (a : Candidate b) :
    Requirement.rowSymbol r s ∈ candidateEdge a ↔ r = a.1.1 ∧ s = a.2 := by
  simp [candidateEdge]

@[simp] theorem colSymbol_mem_candidateEdge {b : ℕ} (c : Col b) (s : Symbol b)
    (a : Candidate b) :
    Requirement.colSymbol c s ∈ candidateEdge a ↔ c = a.1.2 ∧ s = a.2 := by
  simp [candidateEdge]

@[simp] theorem blockSymbol_mem_candidateEdge {b : ℕ} (block : Coord b) (s : Symbol b)
    (a : Candidate b) :
    Requirement.blockSymbol block s ∈ candidateEdge a ↔ block = blockOf a.1 ∧ s = a.2 := by
  simp [candidateEdge]

def Compatible {b : ℕ} (board : Board b) (a : Candidate b) : Prop :=
  ∀ s, board a.1 = some s → a.2 = s

noncomputable def compatibleCandidates {b : ℕ} (board : Board b) : Finset (Candidate b) :=
  by classical exact Finset.univ.filter (Compatible board)

@[simp] theorem mem_compatibleCandidates {b : ℕ} (board : Board b) (a : Candidate b) :
    a ∈ compatibleCandidates board ↔ Compatible board a := by
  classical
  simp [compatibleCandidates]

@[simp] theorem card_coord (b : ℕ) : Fintype.card (Coord b) = b ^ 2 := by
  simp [Coord, pow_two]

@[simp] theorem card_cell (b : ℕ) : Fintype.card (Cell b) = b ^ 4 := by
  simp [Cell, Row, Col, Coord, Fintype.card_prod, pow_succ]
  ring

@[simp] theorem card_candidate (b : ℕ) : Fintype.card (Candidate b) = b ^ 6 := by
  simp [Candidate, Cell, Row, Col, Symbol, Coord, Fintype.card_prod, pow_succ]
  ring

@[simp] theorem card_requirement (b : ℕ) : Fintype.card (Requirement b) = 4 * b ^ 4 := by
  let e : Requirement b ≃ Cell b ⊕ (Cell b ⊕ (Cell b ⊕ Cell b)) :=
    { toFun := fun req => match req with
        | .cell c => .inl c
        | .rowSymbol r s => .inr (.inl (r, s))
        | .colSymbol c s => .inr (.inr (.inl (c, s)))
        | .blockSymbol block s => .inr (.inr (.inr (block, s)))
      invFun := fun x => match x with
        | .inl c => .cell c
        | .inr (.inl (r, s)) => .rowSymbol r s
        | .inr (.inr (.inl (c, s))) => .colSymbol c s
        | .inr (.inr (.inr (block, s))) => .blockSymbol block s
      left_inv := by intro req; cases req <;> rfl
      right_inv := by intro x; rcases x with x | x | x | x <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, card_cell]
  ring

end Sudoku
