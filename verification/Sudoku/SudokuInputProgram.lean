import Sudoku.BitEqualityProgram
import Sudoku.GreedyIndexLookupProgram

/-!
Fixed native programs for the clue-query part of the Sudoku frontend.
The first program compares two prepared unary clue words. The second reads
an actual framed clue table at a runtime unary cell index and then performs
that comparison. Both costs count stack instructions and compiler overhead.
Enumeration of candidates and construction of their requirement offsets are
separate obligations, not free operations performed by these programs.
-/

namespace Sudoku.SudokuInputProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 8 4
abbrev Code := Cmd 8 4

def data (r : Fin 8 → Bool) (xs ys out tmp : List Bool) : Data :=
  ⟨r, ![xs, ys, out, tmp]⟩

def equalityStacks (i : Fin 3) : Fin 4 := ⟨i.val, by omega⟩

theorem equalityStacks_injective : Function.Injective equalityStacks := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin 4 => i.val) h

abbrev atom (a : StructuredProgram.Atom 8 4) : Code := .base (.atom a)
abbrev saveEmpty : Code :=
  .seq (atom (.peek 0 0 1)) (.seq (atom (.bnot 0 0)) (atom (.push 3 0)))
abbrev compareWords : Code := .call
  (ProgramLinking.liftProgram BitEqualityProgram.program id equalityStacks)
abbrev combine : Code :=
  .seq (atom (.pop 3 1 2)) (.seq (atom (.pop 2 0 3))
    (.seq (atom (.bor 0 0 1)) (atom (.push 2 0))))
abbrev command : Code := .seq saveEmpty (.seq compareWords combine)

def saved (d : Data) : Data :=
  (StructuredProgram.Atom.push (3 : Fin 4) (0 : Fin 8)).eval
    ((StructuredProgram.Atom.bnot (0 : Fin 8) 0).eval
      ((StructuredProgram.Atom.peek (0 : Fin 4) (0 : Fin 8) 1).eval d))

def combined (d : Data) : Data :=
  (StructuredProgram.Atom.push (2 : Fin 4) (0 : Fin 8)).eval
    ((StructuredProgram.Atom.bor (0 : Fin 8) 0 1).eval
      ((StructuredProgram.Atom.pop (2 : Fin 4) (0 : Fin 8) 3).eval
        ((StructuredProgram.Atom.pop (3 : Fin 4) (1 : Fin 8) 2).eval d)))

theorem saveEmpty_eval (d : Data) : Eval saveEmpty 3 d (saved d) :=
  (Eval.base (StructuredProgram.Eval.atom (.peek 0 0 1) d)).seq
    ((Eval.base (StructuredProgram.Eval.atom (.bnot 0 0) _)).seq
      (Eval.base (StructuredProgram.Eval.atom (.push 3 0) _)))

theorem combine_eval (d : Data) : Eval combine 4 d (combined d) :=
  (Eval.base (StructuredProgram.Eval.atom (.pop 3 1 2) d)).seq
    ((Eval.base (StructuredProgram.Eval.atom (.pop 2 0 3) _)).seq
      ((Eval.base (StructuredProgram.Eval.atom (.bor 0 0 1) _)).seq
        (Eval.base (StructuredProgram.Eval.atom (.push 2 0) _))))

private theorem saved_data (r : Fin 8 → Bool) (xs ys : List Bool) :
    saved (data r xs ys [] []) =
      data (saved (data r xs ys [] [])).regs xs ys [] [!(xs.head?.getD false)] := by
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [saved, data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, readRegs]

private theorem equality_embedding (frame : Data) (r : Fin 8 → Bool)
    (xs ys out : List Bool) :
    embedState id equalityStacks frame
      ⟨r, BitEqualityProgram.stackState xs ys out⟩ =
        data r xs ys out (frame.stacks 3) := by
  apply embedState_eq id equalityStacks Function.injective_id equalityStacks_injective
  · intro i; rfl
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    exact False.elim (hj ⟨j, rfl⟩)
  · intro j hj
    fin_cases j
    · exact False.elim (hj ⟨0, rfl⟩)
    · exact False.elim (hj ⟨1, rfl⟩)
    · exact False.elim (hj ⟨2, rfl⟩)
    · rfl

private theorem combined_data (r : Fin 8 → Bool) (eq empty : Bool) :
    combined (data r [] [] [eq] [empty]) =
      data (combined (data r [] [] [eq] [empty])).regs [] [] [eq || empty] [] := by
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [combined, data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, readRegs]

/-- One fixed call consumes both supplied words and emits the equality bit
or the empty-clue flag. The scratch stack is physically cleared. -/
theorem command_eval (r : Fin 8 → Bool) (xs ys : List Bool) :
    ∃ t ≤ 12 * (max xs.length ys.length + 1) + 7, ∃ rf : Fin 8 → Bool,
      Eval command t (data r xs ys [] [])
        (data rf [] [] [decide (xs = ys) || !(xs.head?.getD false)] []) := by
  let a := saved (data r xs ys [] [])
  obtain ⟨rf, t, ht, hr⟩ := BitEqualityProgram.entry_correct a.regs xs ys
  change Trace BitEqualityProgram.program t
    ((⟨a.regs, BitEqualityProgram.stackState xs ys []⟩ : State 8 3).withPC
      (some BitEqualityProgram.program.entry))
    ((⟨rf, BitEqualityProgram.stackState [] [] [decide (xs = ys)]⟩ : State 8 3).withPC none)
    at hr
  have hcall := eval_call_lifted BitEqualityProgram.program id equalityStacks a
    Function.injective_id equalityStacks_injective hr
  change Eval compareWords t
    (embedState id equalityStacks a ⟨a.regs, BitEqualityProgram.stackState xs ys []⟩)
    (embedState id equalityStacks a ⟨rf, BitEqualityProgram.stackState [] [] [decide (xs = ys)]⟩)
    at hcall
  rw [equality_embedding, equality_embedding] at hcall
  have ha : a = data a.regs xs ys [] [!(xs.head?.getD false)] := saved_data r xs ys
  have htmp : a.stacks 3 = [!(xs.head?.getD false)] := by rw [ha]; rfl
  rw [htmp, ← ha] at hcall
  have hcomb := combine_eval (data rf [] [] [decide (xs = ys)] [!(xs.head?.getD false)])
  rw [combined_data] at hcomb
  refine ⟨3 + (t + 4), by omega, _, (saveEmpty_eval _).seq (hcall.seq hcomb)⟩

def program := compiled command 0 2

theorem natural_eval (r : Fin 8 → Bool) (clue symbol : ℕ) :
    ∃ t ≤ 12 * (max (clue + 1) (symbol + 2) + 1) + 7, ∃ rf : Fin 8 → Bool,
      Eval command t
        (data r (Encoding.encodeNat clue) (Encoding.encodeNat (symbol + 1)) [] [])
        (data rf [] [] [decide (clue = 0 ∨ clue = symbol + 1)] []) := by
  obtain ⟨t, ht, rf, he⟩ := command_eval r (Encoding.encodeNat clue)
    (Encoding.encodeNat (symbol + 1))
  have hcode : Encoding.encodeNat clue = Encoding.encodeNat (symbol + 1) ↔
      clue = symbol + 1 := Encoding.encodeNat_injective.eq_iff
  have hempty : Bool.not ((Encoding.encodeNat clue).head?.getD false) = decide (clue = 0) := by
    cases clue <;> simp [Encoding.encodeNat, List.replicate_succ]
  have hanswer : (decide (Encoding.encodeNat clue = Encoding.encodeNat (symbol + 1)) ||
      Bool.not ((Encoding.encodeNat clue).head?.getD false)) =
      decide (clue = 0 ∨ clue = symbol + 1) := by
    rw [hempty]
    by_cases h0 : clue = 0 <;> by_cases heq : clue = symbol + 1 <;>
      simp [hcode, h0, heq]
  refine ⟨t, by simpa [Encoding.length_encodeNat, Nat.add_assoc] using ht, rf, ?_⟩
  simpa only [hanswer] using he

/-- Primitive cost for one compatibility test, uniform over clue values. -/
theorem natural_primitive (r : Fin 8 → Bool) (clue symbol : ℕ) :
    ∃ rf : Fin 8 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (12 * (max (clue + 1) (symbol + 2) + 1) + 8))
        (primitiveCfg program ((data r (Encoding.encodeNat clue)
          (Encoding.encodeNat (symbol + 1)) [] []).withPC (some program.entry)))
        (primitiveCfg program ((data rf [] [] [decide (clue = 0 ∨ clue = symbol + 1)] []).withPC none)) := by
  obtain ⟨t, ht, rf, he⟩ := natural_eval r clue symbol
  refine ⟨rf, ?_⟩
  exact (primitive_trace program (compiled_halt_trace he 0 2)).mono
    (Nat.mul_le_mul_left _ (by omega))

end Sudoku.SudokuInputProgram

namespace Sudoku.SudokuInputQueryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 8 6
abbrev Code := Cmd 8 6

def data (r : Fin 8 → Bool) (source payload index clue candidate answer : List Bool) : Data :=
  ⟨r, ![source, payload, index, clue, candidate, answer]⟩

def lookupRegisters (i : Fin 3) : Fin 8 := ⟨i.val, by omega⟩
def lookupStacks (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩
def compareStacks : Fin 4 → Fin 6 := ![3, 4, 5, 1]

theorem lookupRegisters_injective : Function.Injective lookupRegisters := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin 8 => i.val) h

theorem lookupStacks_injective : Function.Injective lookupStacks := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin 6 => i.val) h

theorem compareStacks_injective : Function.Injective compareStacks := by decide

abbrev lookup : Code := .call (ProgramLinking.liftProgram
  GreedyIndexLookupProgram.program lookupRegisters lookupStacks)
abbrev compare : Code := .call (ProgramLinking.liftProgram
  SudokuInputProgram.program id compareStacks)
abbrev command : Code := .seq lookup compare

def program := compiled command 0 5

private theorem lookup_embedding (frame : Data) (src pay idx clue : List Bool)
    (hregs : frame.regs = fun _ => false) :
    embedState lookupRegisters lookupStacks frame
      (GreedyIndexLookupProgram.data false false false src pay idx clue) =
        data (fun _ => false) src pay idx clue (frame.stacks 4) (frame.stacks 5) := by
  apply embedState_eq lookupRegisters lookupStacks lookupRegisters_injective lookupStacks_injective
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    simp [data, hregs]
  · intro j hj
    fin_cases j
    · exact False.elim (hj ⟨0, rfl⟩)
    · exact False.elim (hj ⟨1, rfl⟩)
    · exact False.elim (hj ⟨2, rfl⟩)
    · exact False.elim (hj ⟨3, rfl⟩)
    · rfl
    · rfl

private theorem compare_embedding (frame : Data) (r : Fin 8 → Bool)
    (xs ys out tmp : List Bool) :
    embedState id compareStacks frame (SudokuInputProgram.data r xs ys out tmp) =
      data r (frame.stacks 0) tmp (frame.stacks 2) xs ys out := by
  apply embedState_eq id compareStacks Function.injective_id compareStacks_injective
  · intro i; rfl
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    exact False.elim (hj ⟨j, rfl⟩)
  · intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj ⟨3, rfl⟩)
    · rfl
    · exact False.elim (hj ⟨0, rfl⟩)
    · exact False.elim (hj ⟨1, rfl⟩)
    · exact False.elim (hj ⟨2, rfl⟩)

/-- The table is scanned by actual instructions up to the requested cell.
No table lookup or compatibility answer is supplied as an oracle. The
remaining table suffix survives the call; the index and work words are spent. -/
theorem query_trace (before rest : List (List Bool)) (clue symbol : ℕ)
    (index : List Bool) (hindex : index.length = before.length) :
    ∃ t ≤ GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
        12 * (max (clue + 1) (symbol + 2) + 1) + 20,
      ∃ rf : Fin 8 → Bool,
      Trace program t
        ((data (fun _ => false)
          (ProgramEncoding.encodeRecords (before ++ Encoding.encodeNat clue :: rest))
          [] index [] (Encoding.encodeNat (symbol + 1)) []).withPC (some program.entry))
        ((data rf (ProgramEncoding.encodeRecords rest) [] [] [] []
          [decide (clue = 0 ∨ clue = symbol + 1)]).withPC none) := by
  let start := data (fun _ => false)
    (ProgramEncoding.encodeRecords (before ++ Encoding.encodeNat clue :: rest))
    [] index [] (Encoding.encodeNat (symbol + 1)) []
  let mid := data (fun _ => false) (ProgramEncoding.encodeRecords rest) [] []
    (Encoding.encodeNat clue) (Encoding.encodeNat (symbol + 1)) []
  have hl := GreedyIndexLookupProgram.lookup_trace before (Encoding.encodeNat clue) rest
    [] index [] false hindex
  simp only [List.append_nil] at hl
  have hlookup := eval_call_lifted GreedyIndexLookupProgram.program lookupRegisters lookupStacks
    start lookupRegisters_injective lookupStacks_injective hl
  rw [lookup_embedding _ _ _ _ _ rfl, lookup_embedding _ _ _ _ _ rfl] at hlookup
  change Eval lookup (GreedyIndexLookupProgram.prefixCost before +
    9 * (Encoding.encodeNat clue).length + 11) start mid at hlookup
  obtain ⟨t, ht, rf, he⟩ := SudokuInputProgram.natural_eval (fun _ => false) clue symbol
  have hc := compiled_halt_trace he 0 2
  have hcompare := eval_call_lifted SudokuInputProgram.program id compareStacks mid
    Function.injective_id compareStacks_injective hc
  rw [compare_embedding, compare_embedding] at hcompare
  change Eval compare (t + 1) mid
    (data rf (ProgramEncoding.encodeRecords rest) [] [] [] []
      [decide (clue = 0 ∨ clue = symbol + 1)]) at hcompare
  have hh := compiled_halt_trace (hlookup.seq hcompare) 0 5
  refine ⟨_, ?_, rf, hh⟩
  simp only [Encoding.length_encodeNat]
  omega

/-- One fixed primitive machine runs all clue-table queries. Its compiler
constant is independent of the board dimensions and requested index. -/
theorem query_primitive (before rest : List (List Bool)) (clue symbol : ℕ)
    (index : List Bool) (hindex : index.length = before.length) :
    ∃ rf : Fin 8 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (GreedyIndexLookupProgram.prefixCost before +
          9 * (clue + 1) + 12 * (max (clue + 1) (symbol + 2) + 1) + 20))
        (primitiveCfg program ((data (fun _ => false)
          (ProgramEncoding.encodeRecords (before ++ Encoding.encodeNat clue :: rest))
          [] index [] (Encoding.encodeNat (symbol + 1)) []).withPC (some program.entry)))
        (primitiveCfg program ((data rf (ProgramEncoding.encodeRecords rest) [] [] [] []
          [decide (clue = 0 ∨ clue = symbol + 1)]).withPC none)) := by
  obtain ⟨t, ht, rf, htrace⟩ := query_trace before rest clue symbol index hindex
  exact ⟨rf, primitive_execution program ⟨t, ht, htrace⟩⟩

theorem prefixCost_le (before : List ℕ) (bound : ℕ)
    (h : ∀ a ∈ before, a ≤ bound) :
    GreedyIndexLookupProgram.prefixCost (before.map Encoding.encodeNat) ≤
      (8 * (bound + 1) + 10) * before.length := by
  induction before with
  | nil => simp [GreedyIndexLookupProgram.prefixCost]
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr := ih (fun c hc => h c (by simp [hc]))
    simp only [GreedyIndexLookupProgram.prefixCost, List.map_cons, List.sum_cons,
      List.length_cons, Encoding.length_encodeNat] at *
    nlinarith

/-- A polynomial bound uniform over every clue and cell of a bounded table.
The number of earlier cells and the symbol bound are runtime data, while the
program and primitive compilation factor remain fixed. -/
theorem bounded_query_primitive (before rest : List ℕ) (clue symbol bound : ℕ)
    (hprefix : ∀ a ∈ before, a ≤ bound) (hclue : clue ≤ bound)
    (hsymbol : symbol + 1 ≤ bound) :
    ∃ rf : Fin 8 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (100 * (bound + 2) * (before.length + 1)))
        (primitiveCfg program ((data (fun _ => false)
          (ProgramEncoding.encodeRecords
            (before.map Encoding.encodeNat ++ Encoding.encodeNat clue :: rest.map Encoding.encodeNat))
          [] (List.replicate before.length false) [] (Encoding.encodeNat (symbol + 1)) []).withPC
            (some program.entry)))
        (primitiveCfg program ((data rf (ProgramEncoding.encodeRecords (rest.map Encoding.encodeNat))
          [] [] [] [] [decide (clue = 0 ∨ clue = symbol + 1)]).withPC none)) := by
  obtain ⟨rf, hr⟩ := query_primitive (before.map Encoding.encodeNat)
    (rest.map Encoding.encodeNat) clue symbol (List.replicate before.length false) (by simp)
  refine ⟨rf, hr.mono (Nat.mul_le_mul_left _ ?_)⟩
  have hp := prefixCost_le before bound hprefix
  have hm : max (clue + 1) (symbol + 2) ≤ bound + 1 := by omega
  nlinarith


abbrev readHeaderBit : Code := .base (.atom (.pop 0 0 1))
abbrev headerLoop : Code := .while 0 readHeaderBit
abbrev skipHeader : Code := .seq (.seq readHeaderBit headerLoop) (.base (.atom (.set 1 false)))

private theorem readHeaderBit_eval (r : Fin 8 → Bool)
    (bit : Bool) (source payload index clue candidate answer : List Bool) :
    Eval readHeaderBit 1 (data r (bit :: source) payload index clue candidate answer)
      (data (readRegs r 0 1 (some bit)) source payload index clue candidate answer) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.pop (r := 8) (s := 6) 0 0 1)
    (data r (bit :: source) payload index clue candidate answer))
  convert h using 1
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]

private theorem readHeaderOverwrite (r : Fin 8 → Bool) (a b : Bool) :
    readRegs (readRegs r 0 1 (some a)) 0 1 (some b) = readRegs r 0 1 (some b) := by
  funext i
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp_all [readRegs]

private theorem headerWhileTrue_eval (n : ℕ) (r : Fin 8 → Bool)
    (source payload index clue candidate answer : List Bool) (hr : r 0 = true) :
    Eval headerLoop (2 * n + 3)
      (data r (Encoding.encodeNat n ++ source) payload index clue candidate answer)
      (data (readRegs r 0 1 (some false)) source payload index clue candidate answer) := by
  induction n generalizing r with
  | zero =>
    have hend : Eval headerLoop 1
        (data (readRegs r 0 1 (some false)) source payload index clue candidate answer)
        (data (readRegs r 0 1 (some false)) source payload index clue candidate answer) :=
      Eval.while_false (by simp [data, readRegs])
    have hh := Eval.while_true (by exact hr)
      (readHeaderBit_eval r false source payload index clue candidate answer) hend
    simpa [Encoding.encodeNat] using hh
  | succ n ih =>
    have hi := ih (readRegs r 0 1 (some true)) (by simp [readRegs])
    have hh := Eval.while_true (by exact hr)
      (readHeaderBit_eval r true (Encoding.encodeNat n ++ source)
        payload index clue candidate answer) hi
    rw [readHeaderOverwrite] at hh
    convert hh using 1 <;>
      simp [Encoding.encodeNat, List.replicate_succ,
        Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega

private theorem headerLoop_eval (n : ℕ) (r : Fin 8 → Bool)
    (source payload index clue candidate answer : List Bool) :
    Eval (.seq readHeaderBit headerLoop) (2 * n + 2)
      (data r (Encoding.encodeNat n ++ source) payload index clue candidate answer)
      (data (readRegs r 0 1 (some false)) source payload index clue candidate answer) := by
  cases n with
  | zero =>
    have hend : Eval headerLoop 1
        (data (readRegs r 0 1 (some false)) source payload index clue candidate answer)
        (data (readRegs r 0 1 (some false)) source payload index clue candidate answer) :=
      Eval.while_false (by simp [data, readRegs])
    simpa [Encoding.encodeNat] using
      (readHeaderBit_eval r false source payload index clue candidate answer).seq hend
  | succ n =>
    have hi := headerWhileTrue_eval n (readRegs r 0 1 (some true))
      source payload index clue candidate answer (by simp [readRegs])
    have hh := (readHeaderBit_eval r true (Encoding.encodeNat n ++ source)
      payload index clue candidate answer).seq hi
    rw [readHeaderOverwrite] at hh
    convert hh using 1 <;>
      simp [Encoding.encodeNat, List.replicate_succ,
        Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega

/-- The unary board-width header is physically consumed, one bit per pop.
The reader resets both registers that it used before calling table lookup. -/
theorem skipHeader_eval (n : ℕ) (source payload index clue candidate answer : List Bool) :
    Eval skipHeader (2 * n + 3)
      (data (fun _ => false) (Encoding.encodeNat n ++ source) payload index clue candidate answer)
      (data (fun _ => false) source payload index clue candidate answer) := by
  have hh := headerLoop_eval n (fun _ => false) source payload index clue candidate answer
  have hs := Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.set (s := 6)
    (1 : Fin 8) false) (data (readRegs (fun _ => false) 0 1 (some false))
      source payload index clue candidate answer))
  have hall := hh.seq hs
  convert hall using 1
  apply state_ext
  · funext i
    simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, readRegs]
  · rfl

abbrev boardCommand : Code := .seq skipHeader (.call program)
def boardProgram := compiled boardCommand 0 5

/-- The runtime query now starts with the complete board header followed by
its framed clue table. Header parsing is included in the native bound. -/
theorem full_query_run (width : ℕ) (before rest : List (List Bool))
    (clue symbol : ℕ) (index : List Bool) (hindex : index.length = before.length) :
    ∃ rf : Fin 8 → Bool,
      BitProgram.RunsIn boardProgram (2 * width +
          GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
          12 * (max (clue + 1) (symbol + 2) + 1) + 24)
        ((data (fun _ => false)
          (Encoding.encodeNat width ++ ProgramEncoding.encodeRecords
            (before ++ Encoding.encodeNat clue :: rest))
          [] index [] (Encoding.encodeNat (symbol + 1)) []).withPC (some boardProgram.entry))
        ((data rf (ProgramEncoding.encodeRecords rest) [] [] [] []
          [decide (clue = 0 ∨ clue = symbol + 1)]).withPC none) := by
  obtain ⟨t, ht, rf, hquery⟩ := query_trace before rest clue symbol index hindex
  have hcall : Eval (.call program) t
      (data (fun _ => false)
        (ProgramEncoding.encodeRecords (before ++ Encoding.encodeNat clue :: rest))
        [] index [] (Encoding.encodeNat (symbol + 1)) [])
      (data rf (ProgramEncoding.encodeRecords rest) [] [] [] []
        [decide (clue = 0 ∨ clue = symbol + 1)]) := Eval.call _ hquery
  -- The fixed call retains the query program's proved halt cost.
  have hp := skipHeader_eval width
    (ProgramEncoding.encodeRecords (before ++ Encoding.encodeNat clue :: rest))
    [] index [] (Encoding.encodeNat (symbol + 1)) []
  have hh := compiled_halt_trace (hp.seq hcall) 0 5
  have hbound : 2 * width + 3 + t + 1 ≤ 2 * width +
      GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
      12 * (max (clue + 1) (symbol + 2) + 1) + 24 := by omega
  exact ⟨rf, ⟨_, hbound, hh⟩⟩


theorem full_query_primitive (width : ℕ) (before rest : List (List Bool))
    (clue symbol : ℕ) (index : List Bool) (hindex : index.length = before.length) :
    ∃ rf : Fin 8 → Bool,
      Computation.RunsIn (primitive boardProgram).step
        (primitiveOverhead boardProgram * (2 * width +
          GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
          12 * (max (clue + 1) (symbol + 2) + 1) + 24))
        (primitiveCfg boardProgram ((data (fun _ => false)
          (Encoding.encodeNat width ++ ProgramEncoding.encodeRecords
            (before ++ Encoding.encodeNat clue :: rest))
          [] index [] (Encoding.encodeNat (symbol + 1)) []).withPC (some boardProgram.entry)))
        (primitiveCfg boardProgram ((data rf (ProgramEncoding.encodeRecords rest) [] [] [] []
          [decide (clue = 0 ∨ clue = symbol + 1)]).withPC none)) := by
  obtain ⟨rf, hr⟩ := full_query_run width before rest clue symbol index hindex
  exact ⟨rf, primitive_execution boardProgram hr⟩

end Sudoku.SudokuInputQueryProgram
