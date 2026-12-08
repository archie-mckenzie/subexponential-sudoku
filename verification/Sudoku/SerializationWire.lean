import OAI.Algorithms.SubexponentialSAT.Encoding

/-!
# A compact CNF wire and the exact serializer output fragments

The input wire uses unary numeric fields and unescaped list tags. The native
serializer expands these into the existing upstream escaped representation.
This file proves the byte identities and lengths; execution is proved by the
separate fixed Boolean-stack serializer program.
-/

namespace Sudoku.SerializationWire

open OAI.Algorithms.SubexponentialSAT

/-- List tags without an extra escape frame around each item. -/
def rawList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (enc a ++ rawList enc as)

def rawCNF (n : ℕ) (codes : List (List ℕ)) : List Bool :=
  Encoding.encodeNat n ++ rawList (rawList Encoding.encodeNat) codes

/-- Escape data bits, without adding the final false terminator. -/
def escape (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true, b])

@[simp] theorem escape_nil : escape [] = [] := rfl

@[simp] theorem escape_cons (b : Bool) (bits : List Bool) :
    escape (b :: bits) = true :: b :: escape bits := rfl

@[simp] theorem escape_append (bits rest : List Bool) :
    escape (bits ++ rest) = escape bits ++ escape rest := by
  simp only [escape, List.flatMap_append]

theorem frame_eq (bits : List Bool) :
    Encoding.frame bits = escape bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [Encoding.frame_cons, escape_cons, List.cons_append, ih]

theorem frame_append (bits rest : List Bool) :
    Encoding.frame (bits ++ rest) = escape bits ++ Encoding.frame rest := by
  rw [frame_eq, escape_append, frame_eq, List.append_assoc]

@[simp] theorem length_escape (bits : List Bool) :
    (escape bits).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [escape_cons, List.length_cons, ih]; omega

def repeatBits (pattern : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => pattern ++ repeatBits pattern n

@[simp] theorem repeatBits_zero (pattern : List Bool) : repeatBits pattern 0 = [] := rfl

@[simp] theorem repeatBits_succ (pattern : List Bool) (n : ℕ) :
    repeatBits pattern (n + 1) = pattern ++ repeatBits pattern n := rfl

@[simp] theorem repeatBits_length (pattern : List Bool) (n : ℕ) :
    (repeatBits pattern n).length = n * pattern.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [repeatBits_succ, ih, Nat.add_mul, Nat.add_comm]

/-- A unary literal field, including its inner frame, escaped for the clause. -/
def literalFragment (a : ℕ) : List Bool :=
  escape (Encoding.frame (Encoding.encodeNat a))

@[simp] theorem literalFragment_zero :
    literalFragment 0 = [true, true, true, false, true, false] := rfl

@[simp] theorem literalFragment_succ (a : ℕ) :
    literalFragment (a + 1) = [true, true, true, true] ++ literalFragment a := by
  simp only [literalFragment, Encoding.encodeNat, List.replicate_succ,
    List.cons_append, Encoding.frame_cons, escape_cons]
  rfl

theorem literalFragment_eq (a : ℕ) :
    literalFragment a = repeatBits [true, true, true, true] a ++
      [true, true, true, false, true, false] := by
  induction a with
  | zero => rfl
  | succ a ih => rw [literalFragment_succ, ih, repeatBits_succ, List.append_assoc]

/-- The entire inner list is a single outer escaped frame. -/
def clauseFragment (clause : List ℕ) : List Bool :=
  Encoding.frame (Encoding.encodeList Encoding.encodeNat clause)

@[simp] theorem clauseFragment_nil : clauseFragment [] = [true, false, false] := rfl

@[simp] theorem clauseFragment_cons (a : ℕ) (as : List ℕ) :
    clauseFragment (a :: as) =
      [true, true] ++ literalFragment a ++ clauseFragment as := by
  simp only [clauseFragment, Encoding.encodeList, Encoding.frame_cons, frame_append]
  rfl

def bodyFragment (codes : List (List ℕ)) : List Bool :=
  Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) codes

@[simp] theorem bodyFragment_nil : bodyFragment [] = [false] := rfl

@[simp] theorem bodyFragment_cons (clause : List ℕ) (rest : List (List ℕ)) :
    bodyFragment (clause :: rest) =
      [true] ++ clauseFragment clause ++ bodyFragment rest := rfl

def serialized (n : ℕ) (codes : List (List ℕ)) : List Bool :=
  Encoding.encodeNat n ++ bodyFragment codes

/-- Canonical numerical clause lists serialize to the exact input expected
by the upstream SAT machine, including its ambient-variable header. -/
theorem serialized_canonical {n : ℕ} (F : SAT.CNF (Fin n)) :
    serialized n (Encoding.cnfNumbers F) = Encoding.encodeCNF F := rfl

@[simp] theorem length_literalFragment (a : ℕ) :
    (literalFragment a).length = 4 * a + 6 := by
  simp only [literalFragment, length_escape, Encoding.length_frame, Encoding.length_encodeNat]
  omega

@[simp] theorem length_clauseFragment (clause : List ℕ) :
    (clauseFragment clause).length = 4 * clause.sum + 8 * clause.length + 3 := by
  induction clause with
  | nil => rfl
  | cons a as ih =>
    simp only [clauseFragment_cons, List.length_append, List.length_cons, List.length_nil,
      length_literalFragment, ih, List.sum_cons]
    omega

def codeSum (codes : List (List ℕ)) : ℕ := (codes.map List.sum).sum
def literalCount (codes : List (List ℕ)) : ℕ := (codes.map List.length).sum

@[simp] theorem codeSum_nil : codeSum [] = 0 := rfl
@[simp] theorem codeSum_cons (clause : List ℕ) (rest : List (List ℕ)) :
    codeSum (clause :: rest) = clause.sum + codeSum rest := rfl
@[simp] theorem literalCount_nil : literalCount [] = 0 := rfl
@[simp] theorem literalCount_cons (clause : List ℕ) (rest : List (List ℕ)) :
    literalCount (clause :: rest) = clause.length + literalCount rest := rfl

@[simp] theorem length_bodyFragment (codes : List (List ℕ)) :
    (bodyFragment codes).length =
      4 * codeSum codes + 8 * literalCount codes + 4 * codes.length + 1 := by
  induction codes with
  | nil => rfl
  | cons clause rest ih =>
    simp only [bodyFragment_cons, List.length_append, List.length_cons, List.length_nil,
      length_clauseFragment, ih, codeSum_cons, literalCount_cons]
    omega

theorem length_serialized (n : ℕ) (codes : List (List ℕ)) :
    (serialized n codes).length =
      n + 2 + 4 * codeSum codes + 8 * literalCount codes + 4 * codes.length := by
  simp only [serialized, List.length_append, Encoding.length_encodeNat, length_bodyFragment]
  omega

@[simp] theorem length_rawClause (clause : List ℕ) :
    (rawList Encoding.encodeNat clause).length = clause.sum + 2 * clause.length + 1 := by
  induction clause with
  | nil => rfl
  | cons a as ih =>
    simp only [rawList, List.length_cons, List.length_append, Encoding.length_encodeNat,
      ih, List.sum_cons]
    omega

@[simp] theorem length_rawBody (codes : List (List ℕ)) :
    (rawList (rawList Encoding.encodeNat) codes).length =
      codeSum codes + 2 * literalCount codes + 2 * codes.length + 1 := by
  induction codes with
  | nil => rfl
  | cons clause rest ih =>
    simp only [rawList, List.length_cons, List.length_append, length_rawClause, ih,
      codeSum_cons, literalCount_cons]
    omega

theorem length_rawCNF (n : ℕ) (codes : List (List ℕ)) :
    (rawCNF n codes).length =
      n + 2 + codeSum codes + 2 * literalCount codes + 2 * codes.length := by
  simp only [rawCNF, List.length_append, Encoding.length_encodeNat, length_rawBody]
  omega

theorem rawCNF_length_le_serialized (n : ℕ) (codes : List (List ℕ)) :
    (rawCNF n codes).length ≤ (serialized n codes).length := by
  rw [length_rawCNF, length_serialized]
  omega

theorem rawCNF_canonical_length_le {n : ℕ} (F : SAT.CNF (Fin n)) :
    (rawCNF n (Encoding.cnfNumbers F)).length ≤ Encoding.formulaBitLength F := by
  simpa only [serialized_canonical, Encoding.formulaBitLength] using
    rawCNF_length_le_serialized n (Encoding.cnfNumbers F)

end Sudoku.SerializationWire
