import Sudoku.AssociativeScanBound
import OAI.Algorithms.SubexponentialSAT.ExecClauseLookupProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler

/-!
# Preserving associative lookup on binary DP tables

One fixed finite program copies the table, scans key/payload records with the
upstream bit-string matcher, and clears the unused suffix. The full input
table and reversed query survive. No mask is interpreted as a numeric offset:
the cost depends on the number and lengths of materialized records.
-/

namespace Sudoku.AssociativeTableLookup

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open Subexp.SelectorProgram (rawRecords framedResult scanBudget)

abbrev Data := StructuredProgram.State 5 7

/-- Stacks 0,1,3,4 are scratch; 2 is a reversed query; 5 is the selected
payload frame; 6 is the preserved full table. -/
def data (regs : Fin 5 → Bool) (input query output original : List Bool) : Data :=
  ⟨regs, ![input, [], query, [], [], output, original]⟩

private theorem data_ext (a b : Data) (hr : a.regs = b.regs)
    (hs : a.stacks = b.stacks) : a = b := by
  cases a; cases b; simp_all

abbrev atom (op : StructuredProgram.Atom 5 7) : Cmd 5 7 := .base (.atom op)
abbrev copy : Cmd 5 7 := .call (StackRoutines.copyProgram 6 0 4 0 1)
abbrev setup : Cmd 5 7 := .seq (atom (.set 4 false)) (atom (.peek 0 0 1))

def scanProgram := compiled Subexp.SelectorProgram.scan 0 5
def scanPorts : Fin 6 → Fin 7 := Fin.castAdd 1
abbrev scan : Cmd 5 7 := .call (ProgramLinking.liftProgram scanProgram id scanPorts)
abbrev clear : Cmd 5 7 := .call (StackRoutines.clearProgram 0 0 1)
abbrev command : Cmd 5 7 := .seq copy (.seq setup (.seq scan clear))
def program := compiled command 6 5

theorem copy_eval (regs : Fin 5 → Bool) (table query : List Bool) :
    Eval copy (7 * table.length + 5)
      (data regs [] query [] table)
      (data (readRegs regs 0 1 none) table query [] table) := by
  apply Eval.call
  have h := ListRegisterProgram.copy_run (6 : Fin 7) 0 4 (0 : Fin 5) 1
    (by decide) (by decide) (by decide) (by decide)
    regs (data regs [] query [] table).stacks rfl
  convert h using 1
  · rfl
  · rfl
  · apply congrArg (fun s => BitProgram.Cfg.mk none (readRegs regs 0 1 none) s)
    funext i
    fin_cases i <;> simp [data, StackRoutines.copyStacks]

theorem setup_eval (regs : Fin 5 → Bool) (table query : List Bool) :
    Eval setup 2 (data regs table query [] table)
      (data (readRegs (Function.update regs 4 false) 0 1 table.head?) table query [] table) := by
  have h := Eval.seq (Eval.base (StructuredProgram.Eval.atom (.set 4 false)
    (data regs table query [] table)))
    (Eval.base (StructuredProgram.Eval.atom (.peek 0 0 1)
      (StructuredProgram.Atom.eval (.set 4 false) (data regs table query [] table))))
  convert h using 1
  apply data_ext <;> funext i <;> fin_cases i <;>
    simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

theorem scanPorts_injective : Function.Injective scanPorts := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 7 => x.val) h

private theorem embedded (regs : Fin 5 → Bool) (input query output original : List Bool)
    (frame : Data) (hframe : frame.stacks 6 = original) :
    embedState id scanPorts frame
      (SubexpRecordScan.recordState regs input [] query [] [] output) =
      data regs input query output original := by
  apply ExecClauseLookupProgram.embed_eq _ _ Function.injective_id scanPorts_injective
  · intro i; rfl
  · intro i hi; exact False.elim (hi ⟨i, rfl⟩)
  · intro i; fin_cases i <;> rfl
  · intro i hi
    fin_cases i
    · exact False.elim (hi ⟨0, rfl⟩)
    · exact False.elim (hi ⟨1, rfl⟩)
    · exact False.elim (hi ⟨2, rfl⟩)
    · exact False.elim (hi ⟨3, rfl⟩)
    · exact False.elim (hi ⟨4, rfl⟩)
    · exact False.elim (hi ⟨5, rfl⟩)
    · exact hframe.symm

theorem scan_eval (query : List Bool) (records : List (List Bool × List Bool))
    (regs : Fin 5 → Bool) (hflag : regs 4 = false) :
    ∃ n ≤ scanBudget query records + 1, ∃ regs' tail,
      Eval scan n
        (data (readRegs regs 0 1 (rawRecords records).head?)
          (rawRecords records) query.reverse [] (rawRecords records))
        (data regs' tail query.reverse (framedResult (records.lookup query)) (rawRecords records)) ∧
      regs' 4 = (records.lookup query).isSome ∧ tail.length ≤ (rawRecords records).length := by
  obtain ⟨n, hn, regs', tail, he, hf, ht⟩ :=
    AssociativeScanBound.scan_eval_bounded query records regs hflag
  let frame := data (readRegs regs 0 1 (rawRecords records).head?)
    (rawRecords records) query.reverse [] (rawRecords records)
  have htr := compiled_halt_trace he 0 5
  have h := eval_call_lifted scanProgram id scanPorts frame
    Function.injective_id scanPorts_injective htr
  change Eval scan (n + 1)
    (embedState id scanPorts frame (Subexp.SelectorProgram.ready regs records query))
    (embedState id scanPorts frame
      (SubexpRecordScan.recordState regs' tail [] query.reverse [] []
        (framedResult (records.lookup query)))) at h
  simp only [Subexp.SelectorProgram.ready] at h
  rw [embedded _ _ _ _ _ frame rfl, embedded _ _ _ _ _ frame rfl] at h
  exact ⟨n + 1, Nat.add_le_add_right hn 1, regs', tail, h, hf, ht⟩

theorem clear_eval (regs : Fin 5 → Bool) (tail query output original : List Bool) :
    Eval clear (2 * tail.length + 3)
      (data regs tail query output original)
      (data (readRegs regs 0 1 none) [] query output original) := by
  apply Eval.call
  have h := ListRegisterProgram.clear_run (0 : Fin 7) (0 : Fin 5) 1
    regs (data regs tail query output original).stacks
  convert h using 1
  · rfl
  · rfl
  · apply congrArg (fun s => BitProgram.Cfg.mk none (readRegs regs 0 1 none) s)
    funext i
    fin_cases i <;> simp [data, StackRoutines.clearStacks]

/-- A whole preserving lookup, including copying and suffix cleanup. -/
theorem command_eval (regs : Fin 5 → Bool) (query : List Bool)
    (records : List (List Bool × List Bool)) :
    ∃ n ≤ 9 * (rawRecords records).length + scanBudget query records + 11, ∃ regs',
      Eval command n
        (data regs [] query.reverse [] (rawRecords records))
        (data regs' [] query.reverse (framedResult (records.lookup query)) (rawRecords records)) ∧
      regs' 4 = (records.lookup query).isSome := by
  let copied := readRegs regs 0 1 none
  let reset := Function.update copied 4 false
  have hcopy := copy_eval regs (rawRecords records) query.reverse
  have hsetup := setup_eval copied (rawRecords records) query.reverse
  obtain ⟨n, hn, middle, tail, hscan, hf, ht⟩ := scan_eval query records reset (by simp [reset])
  have hclear := clear_eval middle tail query.reverse
    (framedResult (records.lookup query)) (rawRecords records)
  have hrun := hcopy.seq (hsetup.seq (hscan.seq hclear))
  refine ⟨(7 * (rawRecords records).length + 5) + (2 + (n + (2 * tail.length + 3))),
    by omega, readRegs middle 0 1 none, hrun, ?_⟩
  simpa [readRegs] using hf

/-- A convenient bound solely in terms of encoded table length and query
width, including full restoration of the scratch stacks. -/
theorem command_eval_bound (regs : Fin 5 → Bool) (query : List Bool)
    (records : List (List Bool × List Bool)) :
    ∃ n ≤ 64 * ((rawRecords records).length + 1) * (query.length + 1), ∃ regs',
      Eval command n
        (data regs [] query.reverse [] (rawRecords records))
        (data regs' [] query.reverse (framedResult (records.lookup query)) (rawRecords records)) ∧
      regs' 4 = (records.lookup query).isSome := by
  obtain ⟨n, hn, regs', he, hf⟩ := command_eval regs query records
  have hs := AssociativeScanBound.scanBudget_le_input query records
  refine ⟨n, ?_, regs', he, hf⟩
  nlinarith

/-- The program has fixed registers, stacks and finite control. Its primitive
runtime is polynomial in the actual table and query lengths. -/
theorem primitive_runs (regs : Fin 5 → Bool) (query : List Bool)
    (records : List (List Bool × List Bool)) :
    ∃ regs', Computation.RunsIn (SqrtLogSpace.GuardedCompiler.primitive program).step
      (7 * (9 * (rawRecords records).length + scanBudget query records + 12))
      (SqrtLogSpace.GuardedCompiler.primitiveCfg program
        ((data regs [] query.reverse [] (rawRecords records)).withPC (some program.entry)))
      (SqrtLogSpace.GuardedCompiler.primitiveCfg program
        ((data regs' [] query.reverse (framedResult (records.lookup query))
          (rawRecords records)).withPC none)) ∧
      regs' 4 = (records.lookup query).isSome := by
  obtain ⟨n, hn, regs', he, hf⟩ := command_eval regs query records
  refine ⟨regs', SqrtLogSpace.GuardedCompiler.primitive_execution program ?_, hf⟩
  refine ⟨n + 1, by omega, compiled_halt_trace he 6 5⟩

/-- Correctness of the representation used by a DP table. Repeated states
are harmless because each occurrence stores the same value. -/
theorem lookup_graph {α : Type*} [DecidableEq α]
    (encode : α → List Bool) (hinj : Function.Injective encode)
    (states : List α) (value : α → List Bool) (x : α) (hx : x ∈ states) :
    (states.map (fun y => (encode y, value y))).lookup (encode x) = some (value x) := by
  induction states with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst y
      simp
    · have hkey : encode x ≠ encode y := fun h => hxy (hinj h)
      have hmem : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
      simpa [List.lookup_cons, beq_false_of_ne hkey] using ih hmem

end Sudoku.AssociativeTableLookup
