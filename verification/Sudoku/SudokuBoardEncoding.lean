import Sudoku.SudokuInputIndices

/-! Finite clue data and its explicit unary/framed input representation. -/

namespace Sudoku.InputIndices

open OAI.Algorithms.SubexponentialSAT

/-- An arithmetic clue code: zero means empty; successor indices mean clues. -/
def clueCode {b : ℕ} : Option (Symbol b) → Fin (b ^ 2 + 1)
  | none => ⟨0, by omega⟩
  | some s => ⟨(coordEquiv b s).val + 1, Nat.add_lt_add_right (coordEquiv b s).isLt 1⟩

def clueDecode {b : ℕ} (i : Fin (b ^ 2 + 1)) : Option (Symbol b) :=
  if h : i.val = 0 then none
  else some ((coordEquiv b).symm ⟨i.val - 1, by have := i.isLt; omega⟩)

@[simp] theorem clueDecode_code {b : ℕ} (s : Option (Symbol b)) :
    clueDecode (clueCode s) = s := by
  cases s with
  | none => simp [clueDecode, clueCode]
  | some s =>
    simp only [clueDecode, clueCode, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
    exact congrArg some ((coordEquiv b).symm_apply_apply s)

@[simp] theorem clueCode_decode {b : ℕ} (i : Fin (b ^ 2 + 1)) :
    clueCode (clueDecode i) = i := by
  unfold clueDecode
  split_ifs with h
  · apply Fin.ext
    simpa [clueCode] using h.symm
  · apply Fin.ext
    simp only [clueCode, Equiv.apply_symm_apply]
    have := i.isLt
    omega

theorem clueCode_injective {b : ℕ} : Function.Injective (@clueCode b) :=
  Function.LeftInverse.injective clueDecode_code

/-- The runtime clue test is zero-or-equal on the stored natural codes. -/
theorem allowed_iff_clueCodes {b : ℕ} (board : Board b) (e : Candidate b) :
    allowed board e = true ↔ (clueCode (board e.1)).val = 0 ∨
      (clueCode (board e.1)).val = (coordEquiv b e.2).val + 1 := by
  have hz : (0 : ℕ) = (clueCode (none : Option (Symbol b))).val := rfl
  have hs : (coordEquiv b e.2).val + 1 = (clueCode (some e.2)).val := rfl
  rw [hz, hs]
  simp only [Fin.val_inj, clueCode_injective.eq_iff, allowed_eq_true]
  cases h : board e.1 <;> simp [Compatible, h, eq_comm]

/-- A finite array of arithmetic clue codes, with no chosen enumeration. -/
abbrev DenseBoard (b : ℕ) := Fin (b ^ 4) → Fin (b ^ 2 + 1)

def denseBoard {b : ℕ} (board : Board b) : DenseBoard b :=
  fun i => clueCode (board ((cellEquiv b).symm i))

def boardOfDense {b : ℕ} (input : DenseBoard b) : Board b :=
  fun c => clueDecode (input (cellEquiv b c))

@[simp] theorem boardOfDense_denseBoard {b : ℕ} (board : Board b) :
    boardOfDense (denseBoard board) = board := by
  funext c
  simp [boardOfDense, denseBoard]

@[simp] theorem denseBoard_boardOfDense {b : ℕ} (input : DenseBoard b) :
    denseBoard (boardOfDense input) = input := by
  funext i
  simp [boardOfDense, denseBoard]

theorem boardCodes_injective {b : ℕ} : Function.Injective (@boardCodes b) := by
  intro board₁ board₂ h
  have hcodes (board : Board b) : boardCodes board =
      (List.finRange (b ^ 4)).map (fun i => (denseBoard board i).val) := by
    apply List.map_congr_left
    intro i _
    unfold denseBoard
    cases board ((cellEquiv b).symm i) <;> rfl
  rw [hcodes board₁, hcodes board₂] at h
  have hd : denseBoard board₁ = denseBoard board₂ := by
    funext i
    apply Fin.ext
    exact List.map_inj_left.mp h i (by simp)
  have he := congrArg boardOfDense hd
  simpa using he

/-- The board input is its block width followed by the ordered clue-code list. -/
def boardWire {b : ℕ} (board : Board b) : List Bool :=
  Encoding.encodeNat b ++ Encoding.encodeList Encoding.encodeNat (boardCodes board)

theorem boardWire_length_le {b : ℕ} (board : Board b) :
    (boardWire board).length ≤ b + 2 + (2 * b ^ 2 + 4) * b ^ 4 := by
  have h := Encoding.length_encodeList_upper Encoding.encodeNat (boardCodes board)
    (b ^ 2 + 1) (fun k hk => by simpa using Nat.add_le_add_right (boardCodes_bound board k hk) 1)
  simp only [boardWire, List.length_append, Encoding.length_encodeNat]
  rw [boardCodes_length] at h
  calc
    b + 1 + (Encoding.encodeList Encoding.encodeNat (boardCodes board)).length ≤
      b + 1 + (1 + (2 * (b ^ 2 + 1) + 2) * b ^ 4) := Nat.add_le_add_left h _
    _ = b + 2 + (2 * b ^ 2 + 4) * b ^ 4 := by ring

end Sudoku.InputIndices
