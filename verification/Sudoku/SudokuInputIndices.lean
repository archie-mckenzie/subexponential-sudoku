import Sudoku.Basic
import OAI.Algorithms.SubexponentialSAT.ProgramEncoding
import OAI.Algorithms.SubexponentialSAT.SqrtLog.SquarefreeMask

/-!
Explicit coordinate numbering and an executable Sudoku incidence frontend.
The definitions use arithmetic equivalences, never `Fintype.equivFin`.
The final wire bounds are representation sizes; executing the frontend on a
bit machine is a separate obligation.
-/

namespace Sudoku.InputIndices

open OAI.Algorithms.SubexponentialSAT

/-- Row-major numbering of a pair of block coordinates. -/
def coordEquiv (b : ℕ) : Coord b ≃ Fin (b ^ 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Row-major numbering of cells. -/
def cellEquiv (b : ℕ) : Cell b ≃ Fin (b ^ 4) :=
  ((coordEquiv b).prodCongr (coordEquiv b)).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

/-- Row-major numbering of all `b⁶` candidate placements. -/
def candidateEquiv (b : ℕ) : Candidate b ≃ Fin (b ^ 6) :=
  ((cellEquiv b).prodCongr (coordEquiv b)).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

private def requirementSumEquiv (b : ℕ) :
    Requirement b ≃ Cell b ⊕ (Cell b ⊕ (Cell b ⊕ Cell b)) where
  toFun req := match req with
    | .cell c => .inl c
    | .rowSymbol r s => .inr (.inl (r, s))
    | .colSymbol c s => .inr (.inr (.inl (c, s)))
    | .blockSymbol block s => .inr (.inr (.inr (block, s)))
  invFun x := match x with
    | .inl c => .cell c
    | .inr (.inl (r, s)) => .rowSymbol r s
    | .inr (.inr (.inl (c, s))) => .colSymbol c s
    | .inr (.inr (.inr (block, s))) => .blockSymbol block s
  left_inv := by intro req; cases req <;> rfl
  right_inv := by intro x; rcases x with x | x | x | x <;> rfl

/-- Four consecutive blocks of `b⁴` requirements: cell, row, column, block. -/
def requirementEquiv (b : ℕ) : Requirement b ≃ Fin (4 * b ^ 4) :=
  (requirementSumEquiv b).trans
    (((cellEquiv b).sumCongr
      (((cellEquiv b).sumCongr
        (((cellEquiv b).sumCongr (cellEquiv b)).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (by ring))))

@[simp] theorem coordEquiv_val {b : ℕ} (c : Coord b) :
    (coordEquiv b c).val = c.2.val + b * c.1.val := rfl

@[simp] theorem cellEquiv_val {b : ℕ} (c : Cell b) :
    (cellEquiv b c).val = (coordEquiv b c.2).val + b ^ 2 * (coordEquiv b c.1).val :=
  rfl

@[simp] theorem candidateEquiv_val {b : ℕ} (e : Candidate b) :
    (candidateEquiv b e).val = (coordEquiv b e.2).val + b ^ 2 * (cellEquiv b e.1).val :=
  rfl

@[simp] theorem requirementEquiv_cell_val {b : ℕ} (c : Cell b) :
    (requirementEquiv b (.cell c)).val = (cellEquiv b c).val := rfl

@[simp] theorem requirementEquiv_row_val {b : ℕ} (r : Row b) (s : Symbol b) :
    (requirementEquiv b (.rowSymbol r s)).val = b ^ 4 + (cellEquiv b (r, s)).val :=
  rfl

@[simp] theorem requirementEquiv_col_val {b : ℕ} (c : Col b) (s : Symbol b) :
    (requirementEquiv b (.colSymbol c s)).val = 2 * b ^ 4 + (cellEquiv b (c, s)).val := by
  change b ^ 4 + (b ^ 4 + (cellEquiv b (c, s)).val) = _
  omega

@[simp] theorem requirementEquiv_block_val {b : ℕ} (block : Coord b) (s : Symbol b) :
    (requirementEquiv b (.blockSymbol block s)).val =
      3 * b ^ 4 + (cellEquiv b (block, s)).val := by
  change b ^ 4 + (b ^ 4 + (b ^ 4 + _)) = _
  omega

/-- A board stored in arithmetic cell order. A missing clue is zero; a clue
is one plus its arithmetic symbol index. -/
def boardCodes {b : ℕ} (board : Board b) : List ℕ :=
  (List.finRange (b ^ 4)).map fun i =>
    match board ((cellEquiv b).symm i) with
    | none => 0
    | some s => (coordEquiv b s).val + 1

@[simp] theorem boardCodes_length {b : ℕ} (board : Board b) :
    (boardCodes board).length = b ^ 4 := by simp [boardCodes]

theorem boardCodes_bound {b : ℕ} (board : Board b) (k : ℕ)
    (hk : k ∈ boardCodes board) : k ≤ b ^ 2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  cases h : board ((cellEquiv b).symm i) with
  | none => simp
  | some s => exact (coordEquiv b s).isLt

/-- An executable test of compatibility with the clue in the cell. -/
def allowed {b : ℕ} (board : Board b) (e : Candidate b) : Bool :=
  match board e.1 with
  | none => true
  | some s => decide (e.2 = s)

@[simp] theorem allowed_eq_true {b : ℕ} (board : Board b) (e : Candidate b) :
    allowed board e = true ↔ Compatible board e := by
  cases h : board e.1 <;> simp [allowed, Compatible, h]

/-- The full static family uses every global candidate rank, including
placements disabled by the clues. Recovery and DP masks use these positions. -/
def allCandidates (b : ℕ) : List (Candidate b) :=
  (List.finRange (b ^ 6)).map (candidateEquiv b).symm

@[simp] theorem allCandidates_length (b : ℕ) : (allCandidates b).length = b ^ 6 := by
  simp [allCandidates]

theorem allCandidates_nodup (b : ℕ) : (allCandidates b).Nodup :=
  (List.nodup_finRange _).map (candidateEquiv b).symm.injective

@[simp] theorem allCandidates_getElem (b i : ℕ) (hi : i < b ^ 6) :
    (allCandidates b)[i]'(by simpa using hi) = (candidateEquiv b).symm ⟨i, hi⟩ := by
  simp [allCandidates]

/-- Compatible candidates in increasing arithmetic candidate order. -/
def candidates {b : ℕ} (board : Board b) : List (Candidate b) :=
  ((List.finRange (b ^ 6)).map (candidateEquiv b).symm).filter (allowed board)

@[simp] theorem mem_candidates {b : ℕ} (board : Board b) (e : Candidate b) :
    e ∈ candidates board ↔ Compatible board e := by
  simp only [candidates, List.mem_filter, allowed_eq_true]
  constructor
  · exact And.right
  · intro h
    exact ⟨List.mem_map.mpr ⟨candidateEquiv b e, by simp, by simp⟩, h⟩

theorem candidates_nodup {b : ℕ} (board : Board b) :
    (candidates board).Nodup :=
  ((List.nodup_finRange _).map (candidateEquiv b).symm.injective).filter _

theorem candidates_length_le {b : ℕ} (board : Board b) :
    (candidates board).length ≤ b ^ 6 := by
  simpa [candidates] using
    List.length_filter_le (allowed board)
      ((List.finRange (b ^ 6)).map (candidateEquiv b).symm)

@[simp] theorem candidates_toFinset {b : ℕ} (board : Board b) :
    (candidates board).toFinset = compatibleCandidates board := by
  ext e
  simp

theorem candidates_eq_filter {b : ℕ} (board : Board b) :
    candidates board = (allCandidates b).filter (allowed board) := rfl

/-- Clues disable static family positions; they never renumber the positions. -/
def compatibilityMask {b : ℕ} (board : Board b) : List Bool :=
  (allCandidates b).map (allowed board)

@[simp] theorem compatibilityMask_length {b : ℕ} (board : Board b) :
    (compatibilityMask board).length = b ^ 6 := by simp [compatibilityMask]

@[simp] theorem compatibilityMask_getElem {b : ℕ} (board : Board b)
    (i : ℕ) (hi : i < b ^ 6) :
    (compatibilityMask board)[i]'(by simpa using hi) =
      allowed board ((candidateEquiv b).symm ⟨i, hi⟩) := by
  simp [compatibilityMask, allCandidates]

/-- The four requirement indices of a placement, in constructor order. -/
def scope {b : ℕ} (e : Candidate b) : List (Fin (4 * b ^ 4)) :=
  [requirementEquiv b (.cell e.1),
   requirementEquiv b (.rowSymbol e.1.1 e.2),
   requirementEquiv b (.colSymbol e.1.2 e.2),
   requirementEquiv b (.blockSymbol (blockOf e.1) e.2)]

@[simp] theorem scope_length {b : ℕ} (e : Candidate b) : (scope e).length = 4 := rfl

theorem scope_nodup {b : ℕ} (e : Candidate b) : (scope e).Nodup := by
  simp [scope, (requirementEquiv b).injective.eq_iff]

@[simp] theorem mem_scope {b : ℕ} (e : Candidate b) (u : Requirement b) :
    requirementEquiv b u ∈ scope e ↔ u ∈ candidateEdge e := by
  simp [scope, candidateEdge, (requirementEquiv b).injective.eq_iff]

@[simp] theorem scope_toFinset {b : ℕ} (e : Candidate b) :
    (scope e).toFinset = (candidateEdge e).image (requirementEquiv b) := by
  simp [scope, candidateEdge]

/-- A fixed-width Boolean incidence row, in arithmetic requirement order. -/
def mask {b : ℕ} (e : Candidate b) : List Bool :=
  (List.finRange (4 * b ^ 4)).map fun u => decide (u ∈ scope e)

@[simp] theorem mask_length {b : ℕ} (e : Candidate b) :
    (mask e).length = 4 * b ^ 4 := by simp [mask]

theorem mask_eq_encodeMask {b : ℕ} (e : Candidate b) :
    mask e = SqrtLog.Squarefree.encodeMask ((candidateEdge e).image (requirementEquiv b)) := by
  rw [← scope_toFinset, SqrtLog.Squarefree.encodeMask, List.ofFn_eq_map]
  simp only [mask, List.mem_toFinset]

/-- Every arithmetic candidate rank has one static incidence-mask record. -/
def allRecords (b : ℕ) : List (List Bool) := (allCandidates b).map mask

@[simp] theorem allRecords_length (b : ℕ) : (allRecords b).length = b ^ 6 := by
  simp [allRecords]

theorem allRecords_width {b : ℕ} (row : List Bool) (h : row ∈ allRecords b) :
    row.length = 4 * b ^ 4 := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
  exact mask_length e

/-- The native static family wire; availability is supplied separately by
`compatibilityMask`, so the record count always equals the global mask width. -/
def staticWire (b : ℕ) : List Bool := ProgramEncoding.encodeRecords (allRecords b)

theorem staticWire_length_le (b : ℕ) :
    (staticWire b).length ≤ 1 + (8 * b ^ 4 + 2) * b ^ 6 := by
  have h := ProgramEncoding.encodeRecords_length_le (allRecords b) (4 * b ^ 4)
    (fun row hrow => (allRecords_width row hrow).le)
  simpa only [staticWire, allRecords_length, show 2 * (4 * b ^ 4) = 8 * b ^ 4 by ring]
    using h

/-- Compact compatibility-filtered records for direct semantic reductions.
The native global-position backend instead consumes `allRecords`. -/
def records {b : ℕ} (board : Board b) : List (List Bool) :=
  (candidates board).map mask

@[simp] theorem records_length {b : ℕ} (board : Board b) :
    (records board).length = (candidates board).length := by simp [records]

theorem records_width {b : ℕ} (board : Board b) (row : List Bool)
    (h : row ∈ records board) : row.length = 4 * b ^ 4 := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
  exact mask_length e

/-- A compact compatible-family representation. The native static-family
interface is `staticWire` together with `compatibilityMask`. -/
def wire {b : ℕ} (board : Board b) : List Bool :=
  ProgramEncoding.encodeRecords (records board)

theorem wire_length_le {b : ℕ} (board : Board b) :
    (wire board).length ≤ 1 + (8 * b ^ 4 + 2) * b ^ 6 := by
  have h := ProgramEncoding.encodeRecords_length_le (records board) (4 * b ^ 4)
    (fun row hrow => (records_width board row hrow).le)
  calc
    (wire board).length ≤ 1 + (2 * (4 * b ^ 4) + 2) * (records board).length := h
    _ ≤ 1 + (8 * b ^ 4 + 2) * b ^ 6 := by
      rw [records_length]
      calc
        1 + (2 * (4 * b ^ 4) + 2) * (candidates board).length =
          1 + (8 * b ^ 4 + 2) * (candidates board).length := by ring
        _ ≤ _ := Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (candidates_length_le board)) 1

end Sudoku.InputIndices
