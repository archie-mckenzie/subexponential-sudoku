import Sudoku.SerializationProgram
import Sudoku.RecoveryProgramStack
import OAI.Algorithms.SubexponentialSAT.ParserProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# Paid setup for the width-three canonical clause driver

The input is the concrete compact CNF wire on stack 15. The existing fixed
serializer first constructs the escaped formula. A fixed unary parser moves
the variable-count header to stack 16. Three actual preserving copies produce
the enumeration width and the reversed output header. No natural number is
installed into a stack by the specification for free.
-/

namespace Sudoku.CanonicalDriverSetup

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 15 40
abbrev Code := Cmd 15 40
abbrev unary (n : ℕ) : List Bool := List.replicate n true

def zeroState : Data := ⟨fun _ => false, fun _ => []⟩
def serializerRegs : Fin 4 → Fin 15 := Fin.castAdd 11
def serializerStacks : Fin 2 → Fin 40 := ![15, 17]
def parserRegs : Fin 2 → Fin 15 := Fin.castAdd 13
def parserStacks : Fin 2 → Fin 40 := ![15, 16]

theorem serializerRegs_injective : Function.Injective serializerRegs :=
  Fin.castAdd_injective 4 11
theorem serializerStacks_injective : Function.Injective serializerStacks := by decide
theorem parserRegs_injective : Function.Injective parserRegs :=
  Fin.castAdd_injective 2 13
theorem parserStacks_injective : Function.Injective parserStacks := by decide

def serializer : Code := .call (ProgramLinking.liftProgram
  SerializationProgram.program serializerRegs serializerStacks)
def parseHeader : Code := .call (ProgramLinking.liftProgram
  ParserProgram.natProgram parserRegs parserStacks)

private theorem embed_io (word : List Bool) :
    embedState serializerRegs serializerStacks zeroState
      (StructuredProgram.ioState 0 word) = StructuredProgram.ioState 15 word := by
  apply SubexpScanPrimitives.embedState_eq serializerRegs serializerStacks
    serializerRegs_injective serializerStacks_injective zeroState
    (StructuredProgram.ioState 15 word) (StructuredProgram.ioState 0 word)
  · intro i
    rfl
  · intro i
    fin_cases i <;> simp [serializerStacks, StructuredProgram.ioState]
  · intro j hj
    rfl
  · intro j hj
    have h15 : j ≠ 15 := by
      intro h
      exact hj ⟨0, by simpa [serializerStacks] using h.symm⟩
    simp [zeroState, StructuredProgram.ioState, h15]

theorem serializer_eval (n : ℕ) (codes : List (List ℕ)) :
    Eval serializer (SerializationProgram.instructionCost n codes)
      (StructuredProgram.ioState 15 (SerializationWire.rawCNF n codes))
      (StructuredProgram.ioState 15 (SerializationWire.serialized n codes)) := by
  have h := eval_call_lifted SerializationProgram.program serializerRegs serializerStacks
    zeroState serializerRegs_injective serializerStacks_injective
    (a := StructuredProgram.ioState 0 (SerializationWire.rawCNF n codes))
    (b := StructuredProgram.ioState 0 (SerializationWire.serialized n codes))
    (SerializationProgram.serialize_trace n codes)
  change Eval serializer (SerializationProgram.instructionCost n codes)
    (embedState serializerRegs serializerStacks zeroState
      (StructuredProgram.ioState 0 (SerializationWire.rawCNF n codes)))
    (embedState serializerRegs serializerStacks zeroState
      (StructuredProgram.ioState 0 (SerializationWire.serialized n codes))) at h
  simpa only [embed_io] using h

def headerState (v p : Bool) (source header : List Bool) : Data :=
  ⟨fun i => if i = 0 then v else if i = 1 then p else false,
    fun i => if i = 15 then source else if i = 16 then header else []⟩

private theorem parser_embedding (v p : Bool) (source header : List Bool) :
    embedState parserRegs parserStacks zeroState
      ⟨ParserProgram.pair v p, ParserProgram.pair source header⟩ =
        headerState v p source header := by
  apply SubexpScanPrimitives.embedState_eq parserRegs parserStacks
    parserRegs_injective parserStacks_injective zeroState
    (headerState v p source header)
    ⟨ParserProgram.pair v p, ParserProgram.pair source header⟩
  · intro i
    fin_cases i <;> simp [headerState, parserRegs, ParserProgram.pair]
  · intro i
    fin_cases i <;> simp [headerState, parserStacks, ParserProgram.pair]
  · intro j hj
    have h0 : j ≠ 0 := by
      intro h
      exact hj ⟨0, by simpa [parserRegs] using h.symm⟩
    have h1 : j ≠ 1 := by
      intro h
      exact hj ⟨1, by simpa [parserRegs] using h.symm⟩
    simp [headerState, zeroState, h0, h1]
  · intro j hj
    have h15 : j ≠ 15 := by
      intro h
      exact hj ⟨0, by simpa [parserStacks] using h.symm⟩
    have h16 : j ≠ 16 := by
      intro h
      exact hj ⟨1, by simpa [parserStacks] using h.symm⟩
    simp [headerState, zeroState, h15, h16]

theorem parseHeader_eval (n : ℕ) (body : List Bool) :
    Eval parseHeader (4 * n + 4)
      (StructuredProgram.ioState 15 (Encoding.encodeNat n ++ body))
      (headerState false true body (unary n)) := by
  have h := eval_call_lifted ParserProgram.natProgram parserRegs parserStacks zeroState
    parserRegs_injective parserStacks_injective
    (a := ⟨ParserProgram.pair false false, ParserProgram.pair (Encoding.encodeNat n ++ body) []⟩)
    (b := ⟨ParserProgram.pair false true, ParserProgram.pair body (unary n ++ [])⟩)
    (ParserProgram.nat_trace n body [] false false)
  change Eval parseHeader (4 * n + 4)
    (embedState parserRegs parserStacks zeroState
      ⟨ParserProgram.pair false false, ParserProgram.pair (Encoding.encodeNat n ++ body) []⟩)
    (embedState parserRegs parserStacks zeroState
      ⟨ParserProgram.pair false true, ParserProgram.pair body (unary n ++ [])⟩) at h
  rw [parser_embedding, parser_embedding] at h
  have hs : headerState false false (Encoding.encodeNat n ++ body) [] =
      StructuredProgram.ioState 15 (Encoding.encodeNat n ++ body) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      simp [headerState, StructuredProgram.ioState]
    · funext i
      simp [headerState, StructuredProgram.ioState]
  simpa only [List.append_nil, hs] using h

abbrev atom (a : StructuredProgram.Atom 15 40) : Code := .base (.atom a)
def push (dst : Fin 40) (bit : Bool) : Code :=
  .seq (atom (.set 0 bit)) (atom (.push dst 0))
def pushed (dst : Fin 40) (bit : Bool) (d : Data) : Data :=
  ⟨Function.update d.regs 0 bit, Function.update d.stacks dst (bit :: d.stacks dst)⟩

theorem push_eval (dst : Fin 40) (bit : Bool) (d : Data) :
    Eval (push dst bit) 2 d (pushed dst bit d) := by
  exact (Eval.base (StructuredProgram.Eval.atom (.set 0 bit) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (.push dst 0) _))

abbrev copyHeader (dst : Fin 40) : Code := RecoveryProgramStack.copy 16 dst 2 0 1
abbrev copiedHeader (dst : Fin 40) (d : Data) : Data :=
  RecoveryProgramStack.copyState 16 dst 0 1 d

theorem copyHeader_eval (dst : Fin 40) (hd : dst ≠ 16) (ht : dst ≠ 2)
    (d : Data) (he : d.stacks 2 = []) :
    Eval (copyHeader dst) (7 * (d.stacks 16).length + 5) d (copiedHeader dst d) :=
  RecoveryProgramStack.copy_eval 16 dst 2 0 1 hd.symm (by decide) ht.symm
    (by decide) d he

def prepare : Code := .seq (copyHeader 0) (.seq (copyHeader 0)
  (.seq (push 0 true) (.seq (copyHeader 1) (push 1 false))))

def readyStacks (n : ℕ) (body : List Bool) : Fin 40 → List Bool := fun i =>
  if i = 0 then unary (2 * n + 1)
  else if i = 1 then (Encoding.encodeNat n).reverse
  else if i = 15 then body
  else if i = 16 then unary n
  else []

theorem prepare_eval (n : ℕ) (body : List Bool) :
    ∃ r : Fin 15 → Bool, Eval prepare (21 * n + 19)
      (headerState false true body (unary n)) ⟨r, readyStacks n body⟩ := by
  let a := headerState false true body (unary n)
  let b := copiedHeader 0 a
  let c := copiedHeader 0 b
  let d := pushed 0 true c
  let e := copiedHeader 1 d
  let f := pushed 1 false e
  have ha2 : a.stacks 2 = [] := rfl
  have hb2 : b.stacks 2 = [] := by
    simp [b, a, copiedHeader, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks, headerState]
  have hd2 : d.stacks 2 = [] := by
    simp [d, c, b, a, pushed, copiedHeader, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks, headerState]
  have h := (copyHeader_eval 0 (by decide) (by decide) a ha2).seq
    ((copyHeader_eval 0 (by decide) (by decide) b hb2).seq
      ((push_eval 0 true c).seq
        ((copyHeader_eval 1 (by decide) (by decide) d hd2).seq (push_eval 1 false e))))
  have hf : f.stacks = readyStacks n body := by
    funext i
    by_cases h0 : i = 0
    · subst i
      simp [f, e, d, c, b, a, pushed, copiedHeader, RecoveryProgramStack.copyState,
        StackRoutines.copyStacks, headerState, readyStacks, unary, Encoding.encodeNat,
        two_mul, List.replicate_succ]
    by_cases h1 : i = 1
    · subst i
      simp [f, e, d, c, b, a, pushed, copiedHeader, RecoveryProgramStack.copyState,
        StackRoutines.copyStacks, headerState, readyStacks, unary, Encoding.encodeNat]
    by_cases h15 : i = 15
    · subst i
      simp [f, e, d, c, b, a, pushed, copiedHeader, RecoveryProgramStack.copyState,
        StackRoutines.copyStacks, headerState, readyStacks]
    by_cases h16 : i = 16
    · subst i
      simp [f, e, d, c, b, a, pushed, copiedHeader, RecoveryProgramStack.copyState,
        StackRoutines.copyStacks, headerState, readyStacks]
    · simp [f, e, d, c, b, a, pushed, copiedHeader, RecoveryProgramStack.copyState,
        StackRoutines.copyStacks, headerState, readyStacks, h0, h1, h15, h16]
  have hcost : (7 * (a.stacks 16).length + 5) +
      ((7 * (b.stacks 16).length + 5) + (2 + ((7 * (d.stacks 16).length + 5) + 2))) =
        21 * n + 19 := by
    simp [d, c, b, a, pushed, copiedHeader, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks, headerState, unary]
    omega
  rw [hcost] at h
  refine ⟨f.regs, ?_⟩
  have heq : f = ⟨f.regs, readyStacks n body⟩ :=
    SubexpScanPrimitives.state_ext rfl hf
  rw [← heq]
  exact h

def command : Code := .seq serializer (.seq parseHeader prepare)

def instructionCost (n : ℕ) (codes : List (List ℕ)) : ℕ :=
  SerializationProgram.instructionCost n codes + 25 * n + 23

/-- Actual setup from one raw input word. All iteration and scan scratch
stacks are empty, and the master width is precisely `2*n+1`. -/
theorem command_eval (n : ℕ) (codes : List (List ℕ)) :
    ∃ r : Fin 15 → Bool, Eval command (instructionCost n codes)
      (StructuredProgram.ioState 15 (SerializationWire.rawCNF n codes))
      ⟨r, readyStacks n (SerializationWire.bodyFragment codes)⟩ := by
  obtain ⟨r, hp⟩ := prepare_eval n (SerializationWire.bodyFragment codes)
  have h := (serializer_eval n codes).seq
    ((parseHeader_eval n (SerializationWire.bodyFragment codes)).seq hp)
  have hc : SerializationProgram.instructionCost n codes + ((4 * n + 4) + (21 * n + 19)) =
      instructionCost n codes := by unfold instructionCost; omega
  refine ⟨r, ?_⟩
  simpa only [command, SerializationWire.serialized, hc] using h

theorem instructionCost_le (n : ℕ) (codes : List (List ℕ)) :
    instructionCost n codes ≤ 32 * (SerializationWire.serialized n codes).length + 27 := by
  have hs := SerializationProgram.instructionCost_le n codes
  have hn : n ≤ (SerializationWire.serialized n codes).length := by
    rw [SerializationWire.length_serialized]
    omega
  dsimp [instructionCost]
  omega

end Sudoku.CanonicalDriverSetup
