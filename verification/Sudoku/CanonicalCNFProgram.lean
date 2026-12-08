import Sudoku.CanonicalDriverFinish
import Sudoku.CanonicalLeafProgram

/-!
# A fixed native producer of canonical SAT input

The source is an explicit width-three numeric CNF wire, with arbitrary clause
and literal order. Three fixed unary loops enumerate the finite canonical
clause universe. Every guard, query construction, membership scan, emitted
bit, and final cleanup is supplied by an actual instruction trace.
-/

namespace Sudoku.CanonicalCNFProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SerializationWire
open CanonicalClauseData (decoded Valid)

abbrev Data := State 15 40
abbrev Code := Cmd 15 40

/-- The semantic selection performed by an arbitrary prefix of the fixed traversal. -/
def selectedFrom (rows : List (List ℕ)) (ts : List (ℕ × ℕ × ℕ)) : List (List ℕ) :=
  ((ts.filter fun t => decide (Valid t.1 t.2.1 t.2.2)).map
    (fun t => decoded t.1 t.2.1 t.2.2)).filter (CanonicalClauseEnumeration.contains rows)

theorem fold_selected (rows : List (List ℕ)) (ts : List (ℕ × ℕ × ℕ)) (out : List Bool) :
    ts.foldl (fun out t => CanonicalLeafProgram.step rows t.1 t.2.1 t.2.2 out) out =
      ((selectedFrom rows ts).flatMap CanonicalLeafProgram.record).reverse ++ out := by
  induction ts generalizing out with
  | nil => simp [selectedFrom]
  | cons t ts ih =>
    rw [List.foldl_cons, ih]
    by_cases hv : Valid t.1 t.2.1 t.2.2
    · cases hc : CanonicalClauseEnumeration.contains rows (decoded t.1 t.2.1 t.2.2) <;>
        simp [CanonicalLeafProgram.step, hv, hc, selectedFrom,
          List.reverse_append, List.append_assoc]
    · simp [CanonicalLeafProgram.step, hv, selectedFrom]

theorem tripleFold_selected (n : ℕ) (rows : List (List ℕ)) (out : List Bool) :
    CanonicalTripleLoops.tripleFold (CanonicalLeafProgram.step rows) (2 * n + 1) out =
      ((CanonicalClauseEnumeration.selected (2 * n) rows).flatMap
        CanonicalLeafProgram.record).reverse ++ out := by
  rw [CanonicalTripleLoops.tripleFold_eq_foldl, fold_selected]
  rfl

theorem bodyFragment_records (rows : List (List ℕ)) :
    bodyFragment rows = rows.flatMap CanonicalLeafProgram.record ++ [false] := by
  induction rows with
  | nil => rfl
  | cons C rows ih =>
    simp [bodyFragment_cons, ih, CanonicalLeafProgram.record, clauseFragment,
      List.append_assoc]

def accumulator (n : ℕ) (rows : List (List ℕ)) : List Bool :=
  CanonicalTripleLoops.tripleFold (CanonicalLeafProgram.step rows) (2 * n + 1)
    (Encoding.encodeNat n).reverse

theorem finished_word (n : ℕ) (rows : List (List ℕ)) :
    (false :: accumulator n rows).reverse =
      serialized n (CanonicalClauseEnumeration.selected (2 * n) rows) := by
  rw [accumulator, tripleFold_selected]
  simp [serialized, bodyFragment_records, List.reverse_append, List.append_assoc]

theorem accumulator_length (n : ℕ) (rows : List (List ℕ)) :
    (accumulator n rows).length + 1 =
      (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows)).length := by
  simpa only [List.length_reverse, List.length_cons] using
    congrArg List.length (finished_word n rows)

/-- All three parts are fixed commands; no runtime value selects their syntax. -/
def command : Code := .seq CanonicalDriverSetup.command
  (.seq (CanonicalTripleLoops.threeCoordinates CanonicalLeafProgram.leaf)
    CanonicalDriverFinish.command)

def workBound (n : ℕ) (rows : List (List ℕ)) : ℕ :=
  CanonicalDriverSetup.instructionCost n rows +
    CanonicalTripleLoops.tripleBudget (2 * n + 1)
      (CanonicalLeafProgram.leafBound (2 * n + 1) (bodyFragment rows).length) +
    6 * n + 2 * (bodyFragment rows).length +
    3 * (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows)).length + 35

private theorem command_cost_le (n : ℕ) (rows : List (List ℕ)) (t : ℕ)
    (ht : t ≤ CanonicalTripleLoops.tripleBudget (2 * n + 1)
      (CanonicalLeafProgram.leafBound (2 * n + 1) (bodyFragment rows).length)) :
    CanonicalDriverSetup.instructionCost n rows +
      (t + CanonicalDriverFinish.instructionCost n (bodyFragment rows) (accumulator n rows)) + 1 ≤
      workBound n rows := by
  have hl := accumulator_length n rows
  dsimp only [workBound, CanonicalDriverFinish.instructionCost]
  omega

/-- Concrete execution from the raw numeric wire to the canonical ordered word.
The bound includes the final halt subsequently added by the compiler. -/
theorem command_eval (n : ℕ) (rows : List (List ℕ)) :
    ∃ steps, steps + 1 ≤ workBound n rows ∧ Eval command steps
      (StructuredProgram.ioState 15 (rawCNF n rows))
      (StructuredProgram.ioState 0
        (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows))) := by
  obtain ⟨r, hs⟩ := CanonicalDriverSetup.command_eval n rows
  let d : Data := ⟨r, CanonicalDriverSetup.readyStacks n (bodyFragment rows)⟩
  have hw : (d.stacks 0).length = 2 * n + 1 := by
    simp [d, CanonicalDriverSetup.readyStacks, CanonicalDriverSetup.unary]
  have hr : CanonicalTripleLoops.Ready d := by
    constructor
    · intro i
      fin_cases i <;> simp [d, CanonicalTripleLoops.coordinate,
        CanonicalTripleLoops.remaining, CanonicalDriverSetup.readyStacks]
    · simp [d, CanonicalDriverSetup.readyStacks]
  obtain ⟨t, e, he, hstacks, ht⟩ := CanonicalTripleLoops.threeCoordinates_eval
    CanonicalLeafProgram.leaf (CanonicalLeafProgram.step rows) (2 * n + 1)
    (CanonicalLeafProgram.leafBound (2 * n + 1) (bodyFragment rows).length)
    d hw hr (CanonicalLeafProgram.ready_leaf_spec rows n r)
  have heq : e = CanonicalDriverFinish.source e.regs n (bodyFragment rows)
      (accumulator n rows) := by
    cases e with
    | mk regs stk =>
      apply congrArg (StructuredProgram.State.mk regs)
      simpa [d, CanonicalDriverSetup.readyStacks, CanonicalDriverFinish.source,
        accumulator] using hstacks
  have hf := CanonicalDriverFinish.command_eval e.regs n (bodyFragment rows) (accumulator n rows)
  rw [← heq, finished_word] at hf
  have hrun := hs.seq (he.seq hf)
  exact ⟨_, command_cost_le n rows t ht, hrun⟩

def program := StructuredCalls.compiled command 15 0

theorem serialize_runsIn (n : ℕ) (rows : List (List ℕ)) :
    RunsIn program (workBound n rows)
      (initial program (rawCNF n rows))
      (terminal program (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows))) := by
  obtain ⟨steps, hs, he⟩ := command_eval n rows
  exact ⟨steps + 1, hs, StructuredCalls.compiled_io_trace 15 0 he⟩

/-- Arbitrary explicit width-three lists may contain duplicates and be unordered.
Only their finite-set semantics and in-range literal codes are needed. -/
theorem serialize_canonical {n : ℕ} (F : SAT.CNF (Fin n)) (rows : List (List ℕ))
    (hw : ∀ row ∈ rows, row.length ≤ 3)
    (hb : ∀ row ∈ rows, ∀ x ∈ row, x < 2 * n)
    (hsem : (rows.map List.toFinset).toFinset =
      F.image (fun C => C.image Encoding.literalCode)) :
    RunsIn program (workBound n rows)
      (initial program (rawCNF n rows)) (terminal program (Encoding.encodeCNF F)) := by
  simpa only [CanonicalClauseEnumeration.selected_eq_cnfNumbers F rows hw hb hsem,
    serialized_canonical] using serialize_runsIn n rows

theorem serialize_bitMachine (n : ℕ) (rows : List (List ℕ)) :
    (BitProgram.bitMachine program).OutputsInTime (rawCNF n rows)
      (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows)) (workBound n rows) :=
  BitProgram.bitMachine_outputs program (serialize_runsIn n rows)

theorem serialize_primitive (n : ℕ) (rows : List (List ℕ)) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * workBound n rows)
      ((BitProgram.primitive program).init (rawCNF n rows))
      (BitProgram.primitiveCfg program
        (terminal program (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows)))) := by
  simpa only [BitProgram.primitive_initial] using
    BitProgram.primitive_execution program (serialize_runsIn n rows)

theorem sum_le_mul_length (xs : List ℕ) (M : ℕ) (hM : ∀ x ∈ xs, x ≤ M) :
    xs.sum ≤ M * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hM x (by simp)
    have ht := ih (fun y hy => hM y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    nlinarith

theorem bodyLength_le (n : ℕ) (rows : List (List ℕ))
    (hw : ∀ row ∈ rows, row.length ≤ 3)
    (hb : ∀ row ∈ rows, ∀ x ∈ row, x < 2 * n) :
    (bodyFragment rows).length ≤ 1 + (24 * n + 28) * rows.length := by
  induction rows with
  | nil => simp
  | cons C rows ih =>
    have hc := hw C (by simp)
    have hs : C.sum ≤ 6 * n := by
      calc
        C.sum ≤ 2 * n * C.length :=
          sum_le_mul_length C (2 * n) (fun x hx => (hb C (by simp) x hx).le)
        _ ≤ 2 * n * 3 := Nat.mul_le_mul_left (2 * n) hc
        _ = 6 * n := by omega
    have ht := ih (fun row hr => hw row (by simp [hr]))
      (fun row hr x hx => hb row (by simp [hr]) x hx)
    simp only [bodyFragment_cons, List.length_cons, List.length_nil, List.length_append,
      length_clauseFragment]
    nlinarith

theorem selected_length_le (n : ℕ) (rows : List (List ℕ)) :
    (CanonicalClauseEnumeration.selected (2 * n) rows).length ≤ (2 * n + 1) ^ 3 := by
  unfold CanonicalClauseEnumeration.selected
  apply (List.length_filter_le _ _).trans
  unfold CanonicalClauseEnumeration.candidates
  rw [List.length_map]
  apply (List.length_filter_le _ _).trans
  change (CanonicalTripleLoops.triples (2 * n + 1)).length ≤ (2 * n + 1) ^ 3
  exact le_of_eq (CanonicalTripleLoops.length_triples _)

theorem selected_bodyLength_le (n : ℕ) (rows : List (List ℕ)) :
    (bodyFragment (CanonicalClauseEnumeration.selected (2 * n) rows)).length ≤
      1 + (24 * n + 28) * (2 * n + 1) ^ 3 := by
  have hw : ∀ C ∈ CanonicalClauseEnumeration.selected (2 * n) rows, C.length ≤ 3 := by
    intro C hC
    exact (CanonicalClauseEnumeration.candidate_spec
      ((CanonicalClauseEnumeration.mem_selected C (2 * n) rows).mp hC).1).2.1
  have hb : ∀ C ∈ CanonicalClauseEnumeration.selected (2 * n) rows,
      ∀ x ∈ C, x < 2 * n := by
    intro C hC
    exact (CanonicalClauseEnumeration.candidate_spec
      ((CanonicalClauseEnumeration.mem_selected C (2 * n) rows).mp hC).1).2.2
  exact (bodyLength_le n _ hw hb).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (selected_length_le n rows)) _)

/-- A uniform polynomial in the actual input bit length, including all
enumeration, membership scans, serialization, copying, and cleanup. No width
or in-range hypothesis is needed for the executing producer's time bound. -/
theorem workBound_polynomial (n : ℕ) (rows : List (List ℕ)) :
    workBound n rows ≤ 6000000 * ((rawCNF n rows).length + 1) ^ 5 := by
  let L := (rawCNF n rows).length + 1
  let W := 2 * n + 1
  let B := (bodyFragment rows).length
  let O := (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows)).length
  change workBound n rows ≤ 6000000 * L ^ 5
  have hL : 0 < L := by dsimp [L]; omega
  have hn : n ≤ L := by dsimp [L]; rw [length_rawCNF]; omega
  have hW : W ≤ 3 * L := by dsimp [W]; omega
  have hser : (serialized n rows).length ≤ 4 * L := by
    dsimp [L]
    rw [length_serialized, length_rawCNF]
    omega
  have hB : B ≤ 4 * L := by
    have he : (serialized n rows).length = n + 1 + B := by
      simp only [serialized, List.length_append, Encoding.length_encodeNat, B]
    omega
  have h12 : L ≤ L ^ 2 := by simpa using (Nat.pow_le_pow_right hL (by decide : 1 ≤ 2))
  have h14 : L ≤ L ^ 4 := by simpa using (Nat.pow_le_pow_right hL (by decide : 1 ≤ 4))
  have h15 : L ≤ L ^ 5 := by simpa using (Nat.pow_le_pow_right hL (by decide : 1 ≤ 5))
  have h35 : L ^ 3 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
  have h45 : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
  have hW2 : W ^ 2 ≤ 9 * L ^ 2 := by
    calc
      W ^ 2 ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left hW 2
      _ = 9 * L ^ 2 := by ring
  have hW3 : W ^ 3 ≤ 27 * L ^ 3 := by
    calc
      W ^ 3 ≤ (3 * L) ^ 3 := Nat.pow_le_pow_left hW 3
      _ = 27 * L ^ 3 := by ring
  have hO : O ≤ 2000 * L ^ 4 := by
    have hb := selected_bodyLength_le n rows
    have he : O = n + 1 + (bodyFragment
        (CanonicalClauseEnumeration.selected (2 * n) rows)).length := by
      simp only [O, serialized, List.length_append, Encoding.length_encodeNat]
    have hcoef : 24 * n + 28 ≤ 52 * L := by omega
    have hp : (24 * n + 28) * (2 * n + 1) ^ 3 ≤ 1404 * L ^ 4 := by
      calc
        (24 * n + 28) * (2 * n + 1) ^ 3 ≤ (52 * L) * (27 * L ^ 3) :=
          Nat.mul_le_mul hcoef hW3
        _ = 1404 * L ^ 4 := by ring
    omega
  have hleaf : CanonicalLeafProgram.leafBound W B ≤ 200000 * L ^ 2 := by
    have hb : B + 1 ≤ 5 * L := by omega
    have hw : W + 1 ≤ 4 * L := by omega
    calc
      CanonicalLeafProgram.leafBound W B = 10000 * ((B + 1) * (W + 1)) := by
        unfold CanonicalLeafProgram.leafBound
        ring
      _ ≤ 10000 * ((5 * L) * (4 * L)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hw)
      _ = 200000 * L ^ 2 := by ring
  have hmain : W ^ 3 * CanonicalLeafProgram.leafBound W B ≤ 5400000 * L ^ 5 := by
    calc
      W ^ 3 * CanonicalLeafProgram.leafBound W B ≤
          (27 * L ^ 3) * (200000 * L ^ 2) := Nat.mul_le_mul hW3 hleaf
      _ = 5400000 * L ^ 5 := by ring
  have hsum : W ^ 2 + W + 1 ≤ 13 * L ^ 2 := by omega
  have hfactor : 13 * W + 10 ≤ 49 * L := by omega
  have hcontrol : (W ^ 2 + W + 1) * (13 * W + 10) ≤ 637 * L ^ 5 := by
    calc
      (W ^ 2 + W + 1) * (13 * W + 10) ≤ (13 * L ^ 2) * (49 * L) :=
        Nat.mul_le_mul hsum hfactor
      _ = 637 * L ^ 3 := by ring
      _ ≤ 637 * L ^ 5 := Nat.mul_le_mul_left _ h35
  have hsetup : CanonicalDriverSetup.instructionCost n rows ≤ 155 * L ^ 5 := by
    have h := CanonicalDriverSetup.instructionCost_le n rows
    have hp : CanonicalDriverSetup.instructionCost n rows ≤ 155 * L := by omega
    exact hp.trans (Nat.mul_le_mul_left _ h15)
  have hnp : n ≤ L ^ 5 := hn.trans h15
  have hbp : B ≤ 4 * L ^ 5 := hB.trans (Nat.mul_le_mul_left _ h15)
  have hop : O ≤ 2000 * L ^ 5 := hO.trans (Nat.mul_le_mul_left _ h45)
  change CanonicalDriverSetup.instructionCost n rows +
      CanonicalTripleLoops.tripleBudget W (CanonicalLeafProgram.leafBound W B) +
      6 * n + 2 * B + 3 * O + 35 ≤ 6000000 * L ^ 5
  unfold CanonicalTripleLoops.tripleBudget
  omega

/-- Canonical SAT input from the executing producer, with the closed uniform bound. -/
theorem serialize_canonical_polynomial {n : ℕ} (F : SAT.CNF (Fin n))
    (rows : List (List ℕ)) (hw : ∀ row ∈ rows, row.length ≤ 3)
    (hb : ∀ row ∈ rows, ∀ x ∈ row, x < 2 * n)
    (hsem : (rows.map List.toFinset).toFinset =
      F.image (fun C => C.image Encoding.literalCode)) :
    RunsIn program (6000000 * ((rawCNF n rows).length + 1) ^ 5)
      (initial program (rawCNF n rows)) (terminal program (Encoding.encodeCNF F)) :=
  (serialize_canonical F rows hw hb hsem).mono (workBound_polynomial n rows)

/-- The exact fixed primitive machine has the same uniform bit-polynomial bound. -/
theorem serialize_polynomial (n : ℕ) (rows : List (List ℕ)) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program *
        (6000000 * ((rawCNF n rows).length + 1) ^ 5))
      ((BitProgram.primitive program).init (rawCNF n rows))
      (BitProgram.primitiveCfg program
        (terminal program (serialized n (CanonicalClauseEnumeration.selected (2 * n) rows)))) :=
  (serialize_primitive n rows).mono
    (Nat.mul_le_mul_left _ (workBound_polynomial n rows))

/-- The canonical endpoint for the fixed primitive implementation. -/
theorem serialize_canonical_primitive_polynomial {n : ℕ} (F : SAT.CNF (Fin n))
    (rows : List (List ℕ)) (hw : ∀ row ∈ rows, row.length ≤ 3)
    (hb : ∀ row ∈ rows, ∀ x ∈ row, x < 2 * n)
    (hsem : (rows.map List.toFinset).toFinset =
      F.image (fun C => C.image Encoding.literalCode)) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program *
        (6000000 * ((rawCNF n rows).length + 1) ^ 5))
      ((BitProgram.primitive program).init (rawCNF n rows))
      (BitProgram.primitiveCfg program (terminal program (Encoding.encodeCNF F))) := by
  simpa only [BitProgram.primitive_initial] using
    BitProgram.primitive_execution program
      (serialize_canonical_polynomial F rows hw hb hsem)

end Sudoku.CanonicalCNFProgram
