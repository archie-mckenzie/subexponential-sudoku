import Sudoku.CompactColumnProgram
import Sudoku.GreedyDegreeProgram
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram

/-!
A fixed requirement loop turns static candidate incidence records and a
retained-candidate mask into compact incidence rows. The retained candidate
counter is restarted for each requirement and advances only on retained
candidates. The input family and mask are copied by actual stack routines.
-/
namespace Sudoku.CompactIncidenceProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 4 14
abbrev Code := Cmd 4 14
abbrev atom (a : StructuredProgram.Atom 4 14) : Code := .base (.atom a)

/-- Low nine stacks are the compact-column workspace. High five stacks hold
the immutable family and mask, requirement fuel, header count and final wire. -/
def data (v p f hit : Bool)
    (src pay query work tmp active count out lookup family mask fuel header final : List Bool) :
    Data :=
  ⟨![v, p, f, hit], ![src, pay, query, work, tmp, active, count, out, lookup,
    family, mask, fuel, header, final]⟩

abbrev unary := CompactColumnProgram.unary

def boundary (v p : Bool) (q : ℕ) (out family mask fuel header final : List Bool) : Data :=
  data v p false false [] [] (unary q) [] [] [] [] out [] family mask fuel header final

def setReg (r : Fin 4) (b : Bool) (d : Data) : Data :=
  ⟨Function.update d.regs r b, d.stacks⟩
def pushReg (s : Fin 14) (r : Fin 4) (d : Data) : Data :=
  ⟨d.regs, Function.update d.stacks s (d.regs r :: d.stacks s)⟩
def popReg (s : Fin 14) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 (d.stacks s).head?, Function.update d.stacks s (d.stacks s).tail⟩

theorem set_eval (r : Fin 4) (b : Bool) (d : Data) :
    Eval (atom (.set r b)) 1 d (setReg r b d) := Eval.base (.atom _ _)

theorem push_eval (s : Fin 14) (r : Fin 4) (d : Data) :
    Eval (atom (.push s r)) 1 d (pushReg s r d) := Eval.base (.atom _ _)

theorem pop_eval (s : Fin 14) (d : Data) :
    Eval (atom (.pop s 0 1)) 1 d (popReg s d) := by
  have h := Eval.base (StructuredProgram.Eval.atom (.pop s 0 1) d)
  convert h using 1
  cases hxs : d.stacks s <;>
    simp [popReg, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, hxs]

abbrev tag (s : Fin 14) (b : Bool) : Code :=
  .seq (atom (.set 0 b)) (atom (.push s 0))

theorem tag_eval (s : Fin 14) (b : Bool) (d : Data) :
    Eval (tag s b) 2 d (pushReg s 0 (setReg 0 b d)) :=
  (set_eval 0 b d).seq (push_eval s 0 _)

def columnStacks : Fin 9 → Fin 14 := Fin.castAdd 5
def countRegs : Fin 2 → Fin 4 := Fin.castAdd 2
def countStacks : Fin 2 → Fin 14 := ![0, 12]

theorem columnStacks_injective : Function.Injective columnStacks := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 14 => k.val) h
theorem countRegs_injective : Function.Injective countRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 4 => k.val) h
theorem countStacks_injective : Function.Injective countStacks := by decide

abbrev copyFamily : Code := .call (StackRoutines.copyProgram 9 0 4 0 1)
abbrev copyMask : Code := .call (StackRoutines.copyProgram 10 5 4 0 1)
abbrev copyMaskForCount : Code := .call (StackRoutines.copyProgram 10 0 4 0 1)
abbrev countMask : Code := .call (ProgramLinking.liftProgram GreedyDegreeProgram.program
  countRegs countStacks)
abbrev columnCall : Code := .call (ProgramLinking.liftProgram
  CompactColumnProgram.program id columnStacks)
abbrev clearCounter : Code := CallWorkspace.clearOne 6 0 1
abbrev readFuel : Code := atom (.pop 11 0 1)

/-- This syntax is independent of all three runtime dimensions. -/
abbrev iteration : Code := .seq (tag 7 true)
  (.seq copyFamily (.seq copyMask (.seq columnCall
    (.seq clearCounter (.seq (tag 7 false) (tag 2 true))))))
abbrev loop : Code := .while 1 (.seq iteration readFuel)
abbrev rowsCommand : Code := .seq readFuel loop

abbrev initializeHeader : Code := .seq copyMaskForCount countMask
abbrev finishRows : Code := .seq (tag 7 false)
  (.call (StackRoutines.transferProgram 7 13 0 1))
abbrev prependHeader : Code := .seq (tag 13 false)
  (.call (StackRoutines.transferProgram 12 13 0 1))
abbrev cleanup : Code := CallWorkspace.reset 0 1 [2, 9, 10] [0, 1, 2, 3]
abbrev finish : Code := .seq finishRows (.seq prependHeader cleanup)
abbrev command : Code := .seq initializeHeader (.seq rowsCommand finish)
abbrev program := compiled command 9 13

/-- All requirements are visited, including those with an empty incidence row. -/
def rowsFrom (q : ℕ) : ℕ → List (List Bool) → List Bool → List (List ℕ)
  | 0, _, _ => []
  | t + 1, records, mask =>
      CompactColumnProgram.scan q 0 records mask :: rowsFrom (q + 1) t records mask

def rows (width : ℕ) (records : List (List Bool)) (mask : List Bool) : List (List ℕ) :=
  rowsFrom 0 width records mask

def rowWire (indices : List ℕ) : List Bool :=
  true :: SerializationWire.rawList Encoding.encodeNat indices

def rowsPrefix (rs : List (List ℕ)) : List Bool := (rs.map rowWire).flatten

def wire (width : ℕ) (records : List (List Bool)) (mask : List Bool) : List Bool :=
  Encoding.encodeNat (mask.count true) ++
    SerializationWire.rawList (SerializationWire.rawList Encoding.encodeNat)
      (rows width records mask)

@[simp] theorem rowsFrom_length (q width : ℕ) (records : List (List Bool)) (mask : List Bool) :
    (rowsFrom q width records mask).length = width := by
  induction width generalizing q with
  | zero => rfl
  | succ t ih => simp [rowsFrom, ih]

theorem rawList_eq_prefix (xs : List ℕ) :
    SerializationWire.rawList Encoding.encodeNat xs =
      CompactColumnProgram.entryPrefix xs ++ [false] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [SerializationWire.rawList, CompactColumnProgram.entryPrefix,
      CompactColumnProgram.field, ih, List.append_assoc]

theorem rawRows_eq_prefix (rs : List (List ℕ)) :
    SerializationWire.rawList (SerializationWire.rawList Encoding.encodeNat) rs =
      rowsPrefix rs ++ [false] := by
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    simp [SerializationWire.rawList, rowsPrefix, rowWire, ih, List.append_assoc]

theorem rowWire_reverse (indices : List ℕ) (out : List Bool) :
    (rowWire indices).reverse ++ out =
      false :: (CompactColumnProgram.entryPrefix indices).reverse ++ true :: out := by
  simp [rowWire, rawList_eq_prefix, List.reverse_append, List.append_assoc]

theorem columnCall_eval (width q : ℕ) (records : List (List Bool))
    (out mask fuel header final : List Bool)
    (hq : q ≤ width) (hw : ∀ row ∈ records, row.length = width)
    (hm : mask.length = records.length) :
    ∃ t, t ≤ 100 * (records.length + 1) * (q + width + records.length + 1) + 1 ∧
      Eval columnCall t
        (data false false false false (Encoding.encodeList id records)
          [] (unary q) [] [] mask [] out []
          (Encoding.encodeList id records) mask fuel header final)
        (data false true false false [] [] (unary q) [] [] []
          (unary (mask.count true))
          ((CompactColumnProgram.entryPrefix (CompactColumnProgram.scan q 0 records mask)).reverse ++ out)
          [] (Encoding.encodeList id records) mask fuel header final) := by
  obtain ⟨t, ht, hr⟩ := CompactColumnProgram.scan_runsIn width records (unary q) mask out 0
    (fun row h => by simpa [CompactColumnProgram.unary, hw row h] using hq)
    (fun row h => (hw row h).le) hm
  let smallA := CompactColumnProgram.data false false false false
    (Encoding.encodeList id records) [] (unary q) [] [] mask [] out []
  let smallB := CompactColumnProgram.data false true false false [] [] (unary q) [] [] []
    (unary (mask.count true))
    ((CompactColumnProgram.entryPrefix (CompactColumnProgram.scan q 0 records mask)).reverse ++ out) []
  let bigA := data false false false false (Encoding.encodeList id records)
    [] (unary q) [] [] mask [] out [] (Encoding.encodeList id records) mask fuel header final
  let bigB := data false true false false [] [] (unary q) [] [] []
    (unary (mask.count true))
    ((CompactColumnProgram.entryPrefix (CompactColumnProgram.scan q 0 records mask)).reverse ++ out)
    [] (Encoding.encodeList id records) mask fuel header final
  have hs : Trace CompactColumnProgram.program t
      (smallA.withPC (some CompactColumnProgram.program.entry)) (smallB.withPC none) := by
    simpa [smallA, smallB, CompactColumnProgram.unary] using hr
  have he := eval_call_lifted CompactColumnProgram.program id columnStacks bigA
    Function.injective_id columnStacks_injective hs
  have ha : embedState id columnStacks bigA smallA = bigA := by
    apply embedState_eq id columnStacks Function.injective_id columnStacks_injective
    · intro i; rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
    · intro i hi; rfl
  have hb : embedState id columnStacks bigA smallB = bigB := by
    apply embedState_eq id columnStacks Function.injective_id columnStacks_injective
    · intro i; rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; exact False.elim (hi ⟨i, rfl⟩)
    · intro i hi
      fin_cases i <;> simp [columnStacks, Fin.exists_fin_succ, bigA, bigB, data] at hi ⊢
  rw [ha, hb] at he
  refine ⟨t, ?_, he⟩
  simpa [CompactColumnProgram.unary] using ht

theorem copyFamily_eval (v p : Bool) (q : ℕ)
    (out family mask fuel header final : List Bool) :
    Eval copyFamily (7 * family.length + 5)
      (boundary v p q out family mask fuel header final)
      (data false false false false family [] (unary q) [] [] [] [] out []
        family mask fuel header final) := by
  have h := copy_eval (boundary v p q out family mask fuel header final)
    9 0 4 0 1 (by decide) (by decide) (by decide) (by decide) rfl
  have he : afterCopy (boundary v p q out family mask fuel header final) 9 0 0 1 =
      data false false false false family [] (unary q) [] [] [] [] out []
        family mask fuel header final := by
    apply state_ext <;> funext i <;> fin_cases i <;>
      simp [boundary,data,afterCopy,readRegs,StackRoutines.copyStacks]
  rw [he] at h
  simpa [boundary,data] using h

theorem copyMask_eval (q : ℕ) (out family mask fuel header final : List Bool) :
    Eval copyMask (7 * mask.length + 5)
      (data false false false false family [] (unary q) [] [] [] [] out []
        family mask fuel header final)
      (data false false false false family [] (unary q) [] [] mask [] out []
        family mask fuel header final) := by
  have h := copy_eval
    (data false false false false family [] (unary q) [] [] [] [] out []
      family mask fuel header final)
    10 5 4 0 1 (by decide) (by decide) (by decide) (by decide) rfl
  have he : afterCopy
      (data false false false false family [] (unary q) [] [] [] [] out []
        family mask fuel header final) 10 5 0 1 =
      data false false false false family [] (unary q) [] [] mask [] out []
        family mask fuel header final := by
    apply state_ext <;> funext i <;> fin_cases i <;>
      simp [data,afterCopy,readRegs,StackRoutines.copyStacks]
  rw [he] at h
  simpa [data] using h

theorem readFuel_eval (v p : Bool) (q : ℕ) (out family mask fuel header final : List Bool) :
    Eval readFuel 1 (boundary v p q out family mask fuel header final)
      (boundary (fuel.head?.getD false) fuel.head?.isSome q
        out family mask fuel.tail header final) := by
  convert pop_eval 11 (boundary v p q out family mask fuel header final) using 1
  apply state_ext <;> funext i <;> fin_cases i <;>
    simp [boundary, data, popReg, readRegs]

theorem clearCounter_eval (q k : ℕ) (out family mask fuel header final : List Bool) :
    Eval clearCounter (2 * k + 3)
      (data false true false false [] [] (unary q) [] [] [] (unary k) out []
        family mask fuel header final)
      (boundary false false q out family mask fuel header final) := by
  have h := CallWorkspace.clearOne_eval (6 : Fin 14) (0 : Fin 4) 1
    (data false true false false [] [] (unary q) [] [] [] (unary k) out []
      family mask fuel header final)
  convert h using 1
  · simp [data, CompactColumnProgram.unary]
  · apply state_ext <;> funext i <;> fin_cases i <;>
      simp [boundary, data, CallWorkspace.clearedOne, readRegs, StackRoutines.clearStacks]

theorem tagRow_eval (v p : Bool) (q : ℕ) (out family mask fuel header final : List Bool) :
    Eval (tag 7 true) 2 (boundary v p q out family mask fuel header final)
      (boundary true p q (true :: out) family mask fuel header final) := by
  convert tag_eval 7 true (boundary v p q out family mask fuel header final) using 1
  apply state_ext <;> funext i <;> fin_cases i <;>
    simp [boundary, data, setReg, pushReg]

theorem endRow_eval (q : ℕ) (out family mask fuel header final : List Bool) :
    Eval (.seq (tag 7 false) (tag 2 true)) 4
      (boundary false false q out family mask fuel header final)
      (boundary true false (q + 1) (false :: out) family mask fuel header final) := by
  have h₁ := tag_eval 7 false (boundary false false q out family mask fuel header final)
  have h₂ := tag_eval 2 true (pushReg 7 0 (setReg 0 false
    (boundary false false q out family mask fuel header final)))
  convert h₁.seq h₂ using 1
  apply state_ext <;> funext i <;> fin_cases i <;>
    simp [boundary, data, setReg, pushReg, CompactColumnProgram.unary,
      List.replicate_succ]

def roundBudget (width : ℕ) (records : List (List Bool)) : ℕ :=
  100 * (records.length + 1) * (2 * width + records.length + 1) +
    7 * (Encoding.encodeList id records).length + 9 * records.length + 20

theorem iteration_eval (width q : ℕ) (records : List (List Bool))
    (v p : Bool) (out mask fuel header final : List Bool)
    (hq : q ≤ width) (hw : ∀ row ∈ records, row.length = width)
    (hm : mask.length = records.length) :
    ∃ t, t ≤ roundBudget width records ∧
      Eval iteration t
        (boundary v p q out (Encoding.encodeList id records) mask fuel header final)
        (boundary true false (q + 1)
          ((rowWire (CompactColumnProgram.scan q 0 records mask)).reverse ++ out)
          (Encoding.encodeList id records) mask fuel header final) := by
  have h₁ := tagRow_eval v p q out (Encoding.encodeList id records) mask fuel header final
  have h₂ := copyFamily_eval true p q (true :: out)
    (Encoding.encodeList id records) mask fuel header final
  have h₃ := copyMask_eval q (true :: out)
    (Encoding.encodeList id records) mask fuel header final
  obtain ⟨t, ht, h₄⟩ := columnCall_eval width q records (true :: out) mask fuel header final hq hw hm
  let more := (CompactColumnProgram.entryPrefix
    (CompactColumnProgram.scan q 0 records mask)).reverse ++ true :: out
  have h₅ := clearCounter_eval q (mask.count true) more
    (Encoding.encodeList id records) mask fuel header final
  have h₆ := endRow_eval q more (Encoding.encodeList id records) mask fuel header final
  have hc : mask.count true ≤ records.length := by
    simpa [hm] using (List.count_le_length (a := true) (l := mask))
  have he := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))
  refine ⟨_, ?_, by simpa only [iteration, rowWire_reverse, more, List.cons_append] using he⟩
  have hmul : 100 * (records.length + 1) * (q + width + records.length + 1) ≤
        100 * (records.length + 1) * (2 * width + records.length + 1) := by
    apply Nat.mul_le_mul_left
    omega
  simp only [roundBudget]
  omega

/-- The loop bound counts the fuel pop and branch for every requirement,
including the final failed guard. Empty incidence rows are still emitted. -/
theorem rowsCommand_eval (width q count : ℕ) (records : List (List Bool))
    (v p : Bool) (out mask header final : List Bool)
    (hq : q + count ≤ width) (hw : ∀ row ∈ records, row.length = width)
    (hm : mask.length = records.length) :
    ∃ t, t ≤ count * (roundBudget width records + 2) + 2 ∧
      Eval rowsCommand t
        (boundary v p q out (Encoding.encodeList id records) mask (unary count) header final)
        (boundary false false (q + count)
          ((rowsPrefix (rowsFrom q count records mask)).reverse ++ out)
          (Encoding.encodeList id records) mask [] header final) := by
  induction count generalizing q v p out with
  | zero =>
    have hr := readFuel_eval v p q out (Encoding.encodeList id records) mask [] header final
    have hfalse : Eval loop 1
        (boundary false false q out (Encoding.encodeList id records) mask [] header final)
        (boundary false false q out (Encoding.encodeList id records) mask [] header final) := by
      apply Eval.while_false
      rfl
    have he := hr.seq hfalse
    refine ⟨2, by simp, ?_⟩
    simpa [rowsCommand, loop, rowsFrom, rowsPrefix, CompactColumnProgram.unary] using he
  | succ count ih =>
    have hq' : q ≤ width := by omega
    have hiq : q + 1 + count ≤ width := by omega
    obtain ⟨u, hu, hiter⟩ := iteration_eval width q records true true out mask
      (unary count) header final hq' hw hm
    obtain ⟨t, ht, hrest⟩ := ih (q + 1) true false
      ((rowWire (CompactColumnProgram.scan q 0 records mask)).reverse ++ out) hiq
    have hpop := readFuel_eval v p q out (Encoding.encodeList id records) mask
      (unary (count + 1)) header final
    have hpop' : Eval readFuel 1
        (boundary v p q out (Encoding.encodeList id records) mask (unary (count + 1)) header final)
        (boundary true true q out (Encoding.encodeList id records) mask (unary count) header final) := by
      simpa [CompactColumnProgram.unary, List.replicate_succ] using hpop
    generalize hcost : t = z at hrest
    cases hrest with
    | @seq _ _ r s _ middle _ hr hl =>
      have he := hpop'.seq (Eval.while_true rfl (hiter.seq hr) hl)
      refine ⟨_, ?_, by simpa [rowsCommand, loop, rowsFrom, rowsPrefix,
        List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using he⟩
      simp only [Nat.succ_eq_add_one, Nat.add_mul] at *
      omega

/-- The variable-count header is produced by an actual scan of the retained
mask. It is available even when the requirement count is zero. -/
theorem initialize_eval (family mask fuel : List Bool) :
    Eval initializeHeader (10 * mask.length + mask.count true + 8)
      (boundary false false 0 [] family mask fuel [] [])
      (boundary false false 0 [] family mask fuel (unary (mask.count true)) []) := by
  let initial := boundary false false 0 [] family mask fuel [] []
  let copied := data false false false false mask [] [] [] [] [] [] [] [] family mask fuel [] []
  let counted := boundary false false 0 [] family mask fuel (unary (mask.count true)) []
  have hc : Eval copyMaskForCount (7 * mask.length + 5) initial copied := by
    have h := copy_eval initial 10 0 4 0 1 (by decide) (by decide) (by decide) (by decide) rfl
    have he : afterCopy initial 10 0 0 1 = copied := by
      apply state_ext <;> funext i <;> fin_cases i <;>
        simp [initial,copied,boundary,data,afterCopy,readRegs,
          StackRoutines.copyStacks,CompactColumnProgram.unary]
    rw [he] at h
    simpa [initial,boundary,data] using h
  let smallA : State 2 2 := ⟨![false, false], ![mask, []]⟩
  let smallB : State 2 2 := ⟨![false, false], ![[], unary (mask.count true)]⟩
  have ht : Trace GreedyDegreeProgram.program (3 * mask.length + mask.count true + 3)
      (smallA.withPC (some GreedyDegreeProgram.program.entry)) (smallB.withPC none) := by
    have h := GreedyDegreeProgram.halt_trace mask
    rw [GreedyDegreeProgram.initial_eq] at h
    simpa only [GreedyDegreeProgram.cfg, GreedyDegreeProgram.final,
      GreedyDegreeProgram.program, smallA, smallB, CompactColumnProgram.unary,
      StructuredProgram.State.withPC] using h
  have he := eval_call_lifted GreedyDegreeProgram.program countRegs countStacks copied
    countRegs_injective countStacks_injective ht
  have ha : embedState countRegs countStacks copied smallA = copied := by
    apply embedState_eq countRegs countStacks countRegs_injective countStacks_injective
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
    · intro i hi; rfl
  have hb : embedState countRegs countStacks copied smallB = counted := by
    apply embedState_eq countRegs countStacks countRegs_injective countStacks_injective
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; fin_cases i <;> rfl
    · intro i hi
      fin_cases i <;>
        simp [countStacks, Fin.exists_fin_succ, copied, counted, boundary,
          data, CompactColumnProgram.unary] at hi ⊢
  rw [ha, hb] at he
  convert hc.seq he using 1 <;> omega

/-- Final reversal, unary header emission and erasure of every input/work
stack are all present in the executed syntax. -/
theorem finish_eval (q m : ℕ) (rs : List (List ℕ)) (family mask : List Bool) :
    Eval finish
      (3 * (rowsPrefix rs).length + 3 * m + 2 * q + 2 * family.length +
        2 * mask.length + 26)
      (boundary false false q (rowsPrefix rs).reverse family mask [] (unary m) [])
      (StructuredProgram.ioState 13
        (Encoding.encodeNat m ++
          SerializationWire.rawList (SerializationWire.rawList Encoding.encodeNat) rs)) := by
  let body := SerializationWire.rawList (SerializationWire.rawList Encoding.encodeNat) rs
  let full := Encoding.encodeNat m ++ body
  let a := boundary false false q (rowsPrefix rs).reverse family mask [] (unary m) []
  let b := boundary false false q (false :: (rowsPrefix rs).reverse) family mask [] (unary m) []
  let c := boundary false false q [] family mask [] (unary m) body
  let d := boundary false false q [] family mask [] (unary m) (false :: body)
  let e := boundary false false q [] family mask [] [] full
  have h₁ : Eval (tag 7 false) 2 a b := by
    convert tag_eval 7 false a using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [a,b,boundary,data,setReg,pushReg]
  have h₂ : Eval (.call (StackRoutines.transferProgram 7 13 0 1))
      (3 * ((rowsPrefix rs).length + 1) + 3) b c := by
    have h := transfer_eval b 7 13 0 1 (by decide) (by decide)
    convert h using 1
    · simp [b,boundary,data]
    · apply state_ext <;> funext i <;> fin_cases i <;>
        simp [b,c,boundary,data,afterTransfer,readRegs,StackRoutines.transferStacks,
          body,rawRows_eq_prefix]
  have h₃ : Eval (tag 13 false) 2 c d := by
    convert tag_eval 13 false c using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [c,d,boundary,data,setReg,pushReg]
  have h₄ : Eval (.call (StackRoutines.transferProgram 12 13 0 1)) (3 * m + 3) d e := by
    have h := transfer_eval d 12 13 0 1 (by decide) (by decide)
    convert h using 1
    · simp [d,boundary,data,CompactColumnProgram.unary]
    · apply state_ext <;> funext i <;> fin_cases i <;>
        simp [d,e,boundary,data,afterTransfer,readRegs,StackRoutines.transferStacks,
          full,Encoding.encodeNat,CompactColumnProgram.unary]
  have h₅ : Eval cleanup (2 * q + 2 * family.length + 2 * mask.length + 13) e
      (StructuredProgram.ioState 13 full) := by
    have h := CallWorkspace.reset_eval (0 : Fin 4) 1 ([2,9,10] : List (Fin 14))
      [0,1,2,3] e
    convert h using 1
    · simp [CallWorkspace.clearTime,CallWorkspace.clearedOne,StackRoutines.clearStacks,
        e,boundary,data,CompactColumnProgram.unary] <;> omega
    · apply state_ext <;> funext i <;> fin_cases i <;>
        simp [CallWorkspace.resetState,CallWorkspace.clearedMany,CallWorkspace.clearedOne,
          RegisterResetProgram.cleared,StackRoutines.clearStacks,
          e,boundary,data,StructuredProgram.ioState,readRegs]
  convert (h₁.seq h₂).seq ((h₃.seq h₄).seq h₅) using 1 <;> omega

theorem scan_length_le (q k : ℕ) (records : List (List Bool)) (mask : List Bool) :
    (CompactColumnProgram.scan q k records mask).length ≤ records.length := by
  induction records generalizing k mask with
  | nil => simp [CompactColumnProgram.scan]
  | cons row records ih =>
    have h := ih (k + (mask.head?.getD false).toNat) mask.tail
    simp only [CompactColumnProgram.scan, List.length_cons]
    split
    · simp only [List.length_cons]
      omega
    · omega

theorem entryPrefix_length_le (indices : List ℕ) (bound : ℕ)
    (hi : ∀ j ∈ indices, j ≤ bound) :
    (CompactColumnProgram.entryPrefix indices).length ≤ indices.length * (bound + 2) := by
  induction indices with
  | nil => simp [CompactColumnProgram.entryPrefix]
  | cons j indices ih =>
    have hj := hi j (by simp)
    have ht := ih (fun k hk => hi k (by simp [hk]))
    simp only [CompactColumnProgram.entryPrefix, List.map_cons, List.flatten_cons,
      List.length_append, CompactColumnProgram.field, List.length_cons,
      Encoding.length_encodeNat, Nat.add_mul, Nat.one_mul] at *
    omega

theorem rowWire_length_le (q : ℕ) (records : List (List Bool)) (mask : List Bool) :
    (rowWire (CompactColumnProgram.scan q 0 records mask)).length ≤
      records.length * (records.length + 2) + 2 := by
  have hlength := scan_length_le q 0 records mask
  have hbound := entryPrefix_length_le (CompactColumnProgram.scan q 0 records mask)
    records.length (fun j hj => by
      have h := (CompactColumnProgram.scan_bound q 0 records mask j hj).2
      have hc := CompactColumnProgram.retainedCount_le records mask
      omega)
  have hm := Nat.mul_le_mul_right (records.length + 2) hlength
  simp only [rowWire, List.length_cons, rawList_eq_prefix, List.length_append,
    List.length_nil]
  omega

theorem rowsPrefix_length_le (q count : ℕ) (records : List (List Bool)) (mask : List Bool) :
    (rowsPrefix (rowsFrom q count records mask)).length ≤
      count * (records.length * (records.length + 2) + 2) := by
  induction count generalizing q with
  | zero => simp [rowsFrom, rowsPrefix]
  | succ count ih =>
    have hrow := rowWire_length_le q records mask
    have hrest := ih (q + 1)
    simp only [rowsFrom, rowsPrefix, List.map_cons, List.flatten_cons,
      List.length_append, Nat.add_mul, Nat.one_mul] at *
    omega

theorem family_length (width : ℕ) (records : List (List Bool))
    (hw : ∀ row ∈ records, row.length = width) :
    (Encoding.encodeList id records).length = records.length * (2 * width + 2) + 1 := by
  induction records with
  | nil => simp [Encoding.encodeList]
  | cons row records ih =>
    have hr := hw row (by simp)
    have ht := ih (fun row h => hw row (by simp [h]))
    simp [Encoding.encodeList, hr, ht, Nat.add_mul] <;> omega

/-- An explicit polynomial in the record count and record width. Every term
comes from actual copying, scanning, unary emission, reversal or cleanup. -/
def instructionBound (width candidates : ℕ) : ℕ :=
  width * (100 * (candidates + 1) * (2 * width + candidates + 1) +
    7 * (candidates * (2 * width + 2) + 1) + 9 * candidates + 22) +
    3 * width * (candidates * (candidates + 2) + 2) + 16 * candidates +
    2 * width + 2 * (candidates * (2 * width + 2) + 1) + 36

theorem instructionBound_eq (width candidates : ℕ) :
    instructionBound width candidates =
      214 * width ^ 2 * candidates + 200 * width ^ 2 +
      103 * width * candidates ^ 2 + 233 * width * candidates +
      137 * width + 20 * candidates + 38 := by
  unfold instructionBound
  ring

/-- A conventional cubic polynomial envelope, uniform over all masks. -/
theorem instructionBound_le (width candidates : ℕ) :
    instructionBound width candidates ≤ 1000 * (width + candidates + 1) ^ 3 := by
  rw [instructionBound_eq]
  ring_nf
  omega

/-- The complete fixed command consumes the full candidate family and its
mask and returns the exact compact-row wire in a clean machine workspace. -/
theorem command_eval (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hw : ∀ row ∈ records, row.length = width) (hm : mask.length = records.length) :
    ∃ t, t ≤ instructionBound width records.length ∧
      Eval command t
        (boundary false false 0 [] (Encoding.encodeList id records) mask (unary width) [] [])
        (StructuredProgram.ioState 13 (wire width records mask)) := by
  have h₁ := initialize_eval (Encoding.encodeList id records) mask (unary width)
  obtain ⟨t, ht, h₂⟩ := rowsCommand_eval width 0 width records false false [] mask
    (unary (mask.count true)) [] (by omega) hw hm
  have h₃ := finish_eval width (mask.count true) (rows width records mask)
    (Encoding.encodeList id records) mask
  have h₂' : Eval rowsCommand t
      (boundary false false 0 [] (Encoding.encodeList id records) mask (unary width)
        (unary (mask.count true)) [])
      (boundary false false width (rowsPrefix (rows width records mask)).reverse
        (Encoding.encodeList id records) mask [] (unary (mask.count true)) []) := by
    simpa [rows] using h₂
  have hp := rowsPrefix_length_le 0 width records mask
  have hc : mask.count true ≤ records.length := by
    simpa [hm] using (List.count_le_length (a := true) (l := mask))
  have hsize := family_length width records hw
  refine ⟨_, ?_, h₁.seq (h₂'.seq h₃)⟩
  have hp3 := Nat.mul_le_mul_left 3 hp
  simp only [rows, roundBudget, instructionBound, hm, hsize] at ht hp3 ⊢
  ring_nf at ht hp3 ⊢
  omega

theorem program_runsIn (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hw : ∀ row ∈ records, row.length = width) (hm : mask.length = records.length) :
    RunsIn program (instructionBound width records.length + 1)
      ((boundary false false 0 [] (Encoding.encodeList id records) mask (unary width) [] []).withPC
        (some program.entry))
      ((StructuredProgram.ioState 13 (wire width records mask)).withPC none) := by
  obtain ⟨t, ht, he⟩ := command_eval width records mask hw hm
  exact ⟨t + 1, by omega, compiled_halt_trace he 9 13⟩

/-- The primitive multiplier belongs to this single fixed program and is
independent of the board, retained mask, record count and requirement count. -/
theorem primitive_runs (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hw : ∀ row ∈ records, row.length = width) (hm : mask.length = records.length) :
    Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (instructionBound width records.length + 1))
      (primitiveCfg program
        ((boundary false false 0 [] (Encoding.encodeList id records) mask (unary width) [] []).withPC
          (some program.entry)))
      (primitiveCfg program ((StructuredProgram.ioState 13 (wire width records mask)).withPC none)) :=
  primitive_execution program (program_runsIn width records mask hw hm)

end Sudoku.CompactIncidenceProgram
