import Sudoku.CanonicalClauseData
import Sudoku.RecoveryProgramStack

/-!
# A fixed query encoder for the canonical three-coordinate traversal

Zero coordinates are padding. A positive coordinate `a` denotes literal code
`a - 1`. Its complete encoded-list item is `2*a` true bits followed by two
false bits. The program constructs those items with measured preserving
copies, then reverses the completed word with an actual stack routine.
-/

namespace Sudoku.CanonicalTupleProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open RecoveryProgramStack

abbrev Data := State 15 40
abbrev Code := Cmd 15 40
abbrev unary (n : ℕ) : List Bool := List.replicate n true
abbrev decoded := CanonicalClauseData.decoded
abbrev Valid := CanonicalClauseData.Valid

/-- The item before its final reversal. -/
def reversePiece (n : ℕ) : List Bool :=
  if n = 0 then [] else false :: false :: (unary n ++ unary n)

def piece (n : ℕ) : List Bool :=
  if n = 0 then [] else true :: Encoding.frame (Encoding.encodeNat (n - 1))

theorem frame_unary (n : ℕ) :
    Encoding.frame (Encoding.encodeNat n) =
      List.replicate (2 * n + 1) true ++ [false, false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    change true :: true :: Encoding.frame (Encoding.encodeNat n) =
      List.replicate (2 * (n + 1) + 1) true ++ [false, false]
    rw [ih, hn]
    simp only [List.replicate_succ, List.cons_append]

theorem reversePiece_eq (n : ℕ) : reversePiece n = (piece n).reverse := by
  cases n with
  | zero => simp [reversePiece, piece]
  | succ n =>
    have hn : 2 * n + 1 + 1 = (n + 1) + (n + 1) := by omega
    simp only [reversePiece, piece, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, frame_unary, List.reverse_cons,
      List.reverse_append, List.reverse_replicate]
    simp [unary, ← List.replicate_add, ← List.replicate_succ', hn,
      List.append_assoc]

def decodeList (xs : List ℕ) : List ℕ :=
  (xs.filter (fun n => n ≠ 0)).map (fun n => n - 1)

theorem encode_decodeList (xs : List ℕ) :
    Encoding.encodeList Encoding.encodeNat (decodeList xs) =
      xs.flatMap piece ++ [false] := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    by_cases hn : n = 0
    · simpa [decodeList, piece, hn] using ih
    · simpa [decodeList, piece, hn, Encoding.encodeList, List.append_assoc] using
        congrArg (fun rest => (true :: Encoding.frame (Encoding.encodeNat (n - 1))) ++ rest) ih

def reversedQuery (a b c : ℕ) : List Bool :=
  false :: (reversePiece c ++ reversePiece b ++ reversePiece a)

theorem reversedQuery_eq (a b c : ℕ) :
    reversedQuery a b c =
      (Encoding.encodeList Encoding.encodeNat (decoded a b c)).reverse := by
  have he := encode_decodeList [a, b, c]
  change Encoding.encodeList Encoding.encodeNat (decoded a b c) = _ at he
  rw [he]
  simp [reversedQuery, reversePiece_eq, List.reverse_append, List.append_assoc]

theorem reversePiece_length_le (n : ℕ) : (reversePiece n).length ≤ 2 * n + 2 := by
  by_cases h : n = 0 <;> simp [reversePiece, h, unary] <;> omega

theorem reversedQuery_length_le (a b c : ℕ) :
    (reversedQuery a b c).length ≤ 2 * (a + b + c) + 7 := by
  have ha := reversePiece_length_le a
  have hb := reversePiece_length_le b
  have hc := reversePiece_length_le c
  simp only [reversedQuery, List.length_cons, List.length_append]
  omega

theorem query_length_le (a b c : ℕ) :
    (Encoding.encodeList Encoding.encodeNat (decoded a b c)).length ≤
      2 * (a + b + c) + 7 := by
  simpa only [reversedQuery_eq, List.length_reverse] using
    reversedQuery_length_le a b c

abbrev atom (op : StructuredProgram.Atom 15 40) : Code := .base (.atom op)

def peek (source : Fin 40) : Code := atom (.peek source 0 1)

def peeked (source : Fin 40) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 (d.stacks source).head?, d.stacks⟩

theorem peek_eval (source : Fin 40) (d : Data) :
    Eval (peek source) 1 d (peeked source d) :=
  .base (.atom _ _)

/-- All list and numeric tags are written by fixed bit instructions. -/
def positivePiece (source : Fin 40) : Code :=
  .seq (copy source 29 2 0 1)
    (.seq (copy source 29 2 0 1)
      (.seq (pushFalse 29 0) (pushFalse 29 0)))

def field (source : Fin 40) : Code :=
  .seq (peek source) (.ite 1 (positivePiece source) (.base .skip))

def fieldCost (n : ℕ) : ℕ := if n = 0 then 2 else 14 * n + 16

def fieldResult (n : ℕ) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update d.stacks 29 (reversePiece n ++ d.stacks 29)⟩

theorem positivePiece_eval (source : Fin 40) (hsource : source ≠ 29)
    (htmp : source ≠ 2) (n : ℕ) (d : Data)
    (hs : d.stacks source = unary (n + 1)) (h2 : d.stacks 2 = []) :
    Eval (positivePiece source) (14 * (n + 1) + 14) d (fieldResult (n + 1) d) := by
  let d₁ := copyState source 29 0 1 d
  let d₂ := copyState source 29 0 1 d₁
  let d₃ := pushFalseState 29 0 d₂
  let d₄ := pushFalseState 29 0 d₃
  have h₁ := copy_eval source 29 2 0 1 hsource htmp (by decide) (by decide) d h2
  have h2' : d₁.stacks 2 = [] := by
    simp [d₁, copyState, StackRoutines.copyStacks, h2]
  have hs' : d₁.stacks source = unary (n + 1) := by
    simp [d₁, copyState, StackRoutines.copyStacks, hsource, hs]
  have h₂ := copy_eval source 29 2 0 1 hsource htmp (by decide) (by decide) d₁ h2'
  have h₃ := pushFalse_eval (29 : Fin 40) (0 : Fin 15) d₂
  have h₄ := pushFalse_eval (29 : Fin 40) (0 : Fin 15) d₃
  have he : d₄ = fieldResult (n + 1) d := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j
      by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;>
        simp [d₄, d₃, d₂, d₁, pushFalseState, copyState, fieldResult, readRegs,
          h0, h1]
    · funext j
      by_cases hj : j = 29
      · subst j
        simp [d₄, d₃, d₂, d₁, pushFalseState, copyState, fieldResult,
          StackRoutines.copyStacks, hsource, hs, reversePiece, unary,
          List.replicate_add, List.append_assoc]
      · simp [d₄, d₃, d₂, d₁, pushFalseState, copyState, fieldResult,
          StackRoutines.copyStacks, hj]
  have h := h₁.seq (h₂.seq (h₃.seq h₄))
  change Eval (positivePiece source) _ d d₄ at h
  rw [he] at h
  simpa only [hs, hs', List.length_replicate,
    show 7 * (n + 1) + 5 + (7 * (n + 1) + 5 + (2 + 2)) =
      14 * (n + 1) + 14 by omega] using h

theorem field_eval (source : Fin 40) (hsource : source ≠ 29)
    (htmp : source ≠ 2) (n : ℕ) (d : Data)
    (hs : d.stacks source = unary n) (h2 : d.stacks 2 = []) :
    Eval (field source) (fieldCost n) d (fieldResult n d) := by
  cases n with
  | zero =>
    have hp : (peeked source d).regs 1 = false := by simp [peeked, readRegs, hs, unary]
    have he : peeked source d = fieldResult 0 d := by
      simp [peeked, fieldResult, hs, unary, reversePiece]
    have h := (peek_eval source d).seq
      (Eval.ite_false (yes := positivePiece source) hp
        (Eval.base (StructuredProgram.Eval.skip (peeked source d))))
    rw [he] at h
    exact h
  | succ n =>
    have hp : (peeked source d).regs 1 = true := by
      simp [peeked, readRegs, hs, unary, List.replicate_succ]
    have hh := positivePiece_eval source hsource htmp n (peeked source d) hs h2
    have he : fieldResult (n + 1) (peeked source d) = fieldResult (n + 1) d := by
      simp [fieldResult, peeked, StackRoutines.readRegs_reset]
    rw [he] at hh
    have h := (peek_eval source d).seq (Eval.ite_true (no := .base .skip) hp hh)
    simpa only [field, fieldCost, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte, show 1 + (14 * (n + 1) + 14 + 1) = 14 * (n + 1) + 16 by omega] using h

def fields : Code := .seq (field 3) (.seq (field 4) (field 5))

def fieldsResult (a b c : ℕ) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update d.stacks 29
      (reversePiece c ++ reversePiece b ++ reversePiece a ++ d.stacks 29)⟩

theorem fields_eval (a b c : ℕ) (d : Data)
    (h3 : d.stacks 3 = unary a) (h4 : d.stacks 4 = unary b)
    (h5 : d.stacks 5 = unary c) (h2 : d.stacks 2 = []) :
    Eval fields (fieldCost a + (fieldCost b + fieldCost c)) d (fieldsResult a b c d) := by
  have ha := field_eval 3 (by decide) (by decide) a d h3 h2
  have hb := field_eval 4 (by decide) (by decide) b (fieldResult a d)
    (by simpa [fieldResult] using h4) (by simpa [fieldResult] using h2)
  have hc := field_eval 5 (by decide) (by decide) c (fieldResult b (fieldResult a d))
    (by simpa [fieldResult] using h5) (by simpa [fieldResult] using h2)
  have he : fieldResult c (fieldResult b (fieldResult a d)) = fieldsResult a b c d := by
    simp [fieldResult, fieldsResult, StackRoutines.readRegs_reset, List.append_assoc]
  simpa only [fields, he] using ha.seq (hb.seq hc)

/-- One fixed source command. Runtime coordinates occur only on its stacks. -/
def query : Code :=
  .seq fields (.seq (pushFalse 29 0) (transfer 29 26 0 1))

def queryCost (a b c : ℕ) : ℕ :=
  fieldCost a + (fieldCost b + fieldCost c) +
    (2 + (3 * (reversedQuery a b c).length + 3))

def queryResult (a b c : ℕ) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update d.stacks 26 (Encoding.encodeList Encoding.encodeNat (decoded a b c))⟩

theorem query_eval (a b c : ℕ) (d : Data)
    (h3 : d.stacks 3 = unary a) (h4 : d.stacks 4 = unary b)
    (h5 : d.stacks 5 = unary c) (h2 : d.stacks 2 = [])
    (h26 : d.stacks 26 = []) (h29 : d.stacks 29 = []) :
    Eval query (queryCost a b c) d (queryResult a b c d) := by
  let d₁ := fieldsResult a b c d
  let d₂ := pushFalseState 29 0 d₁
  have hf := fields_eval a b c d h3 h4 h5 h2
  have hp := pushFalse_eval (29 : Fin 40) (0 : Fin 15) d₁
  have ht := transfer_eval (29 : Fin 40) 26 (0 : Fin 15) 1 (by decide) (by decide) d₂
  have hword : d₂.stacks 29 = reversedQuery a b c := by
    simp [d₂, d₁, pushFalseState, fieldsResult, reversedQuery, h29]
  have he : transferState 29 26 0 1 d₂ = queryResult a b c d := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j
      by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;>
        simp [d₂, d₁, transferState, pushFalseState, fieldsResult, queryResult,
          readRegs, h0, h1]
    · funext j
      by_cases hq : j = 26
      · subst j
        have hd26 : d₂.stacks 26 = [] := by
          simp [d₂, d₁, pushFalseState, fieldsResult, h26]
        change (d₂.stacks 29).reverse ++ d₂.stacks 26 =
          Encoding.encodeList Encoding.encodeNat (decoded a b c)
        rw [hword, hd26, reversedQuery_eq, List.reverse_reverse, List.append_nil]
      · by_cases hr : j = 29
        · subst j
          simp [transferState, StackRoutines.transferStacks, queryResult, h29]
        · simp [transferState, StackRoutines.transferStacks, queryResult,
            d₂, d₁, pushFalseState, fieldsResult, hq, hr]
  rw [he, hword] at ht
  exact hf.seq (hp.seq ht)

theorem queryCost_le (a b c : ℕ) : queryCost a b c ≤ 100 * (a + b + c + 1) := by
  have hfield (n : ℕ) : fieldCost n ≤ 14 * n + 16 := by
    by_cases h : n = 0 <;> simp [fieldCost, h]
  have ha := hfield a
  have hb := hfield b
  have hc := hfield c
  have hl := reversedQuery_length_le a b c
  dsimp [queryCost]
  omega

theorem query_output (a b c : ℕ) (d : Data) :
    (queryResult a b c d).stacks 26 =
      Encoding.encodeList Encoding.encodeNat (decoded a b c) := by
  simp [queryResult]

theorem query_frame (a b c : ℕ) (d : Data) (j : Fin 40) (hj : j ≠ 26) :
    (queryResult a b c d).stacks j = d.stacks j := by
  simp [queryResult, hj]

end Sudoku.CanonicalTupleProgram
