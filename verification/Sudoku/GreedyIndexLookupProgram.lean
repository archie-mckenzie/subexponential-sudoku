import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import Sudoku.CallWorkspace

/-!
A fixed record-indexing program converts the offset returned by the minimum
program to the actual unary vertex identifier. The index is runtime stack data;
the instruction table is independent of the number and lengths of the records.
-/

namespace Sudoku.GreedyIndexLookupProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 3 4
abbrev Code := Cmd 3 4

def data (v p f : Bool) (source payload index output : List Bool) : Data :=
  ⟨![v, p, f], ![source, payload, index, output]⟩

def ports : RecordPrograms.Ports 3 4 where
  tag := 0
  present := 1
  found := 2
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

abbrev atom (a : StructuredProgram.Atom 3 4) : Code := .base (.atom a)
abbrev readIndex : Code := atom (.pop 2 0 1)
abbrev readRecord : Code := .seq (atom (.pop 0 0 1)) (RecordPrograms.reader ports)
abbrev clearPayload : Code := .call (StackRoutines.clearProgram 1 0 1)
abbrev skipRecord : Code := .seq readRecord clearPayload
abbrev skipLoop : Code := .while 1 (.seq skipRecord readIndex)
abbrev emitPayload : Code := .call (StackRoutines.transferProgram 1 3 0 1)
abbrev command : Code := .seq readIndex (.seq skipLoop (.seq readRecord emitPayload))

private theorem recordState_data (v p f : Bool) (src pay idx out : List Bool) :
    RecordPrograms.state ports (data false false f [] [] idx out) v p f src pay =
      data v p f src pay idx out := by
  apply state_ext
  · funext i; fin_cases i <;> simp [RecordPrograms.state, ports, data]
  · funext i; fin_cases i <;> simp [RecordPrograms.state, ports, data]

theorem readIndex_eval (v p f : Bool) (src pay idx out : List Bool) :
    Eval readIndex 1 (data v p f src pay idx out)
      (data (idx.head?.getD false) idx.head?.isSome f src pay idx.tail out) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.pop (r := 3) (s := 4) 2 0 1) (data v p f src pay idx out))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, readRegs]
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]

theorem readRecord_eval (v p f : Bool) (row tail idx out : List Bool) :
    Eval readRecord (6 * row.length + 5)
      (data v p f (true :: (Encoding.frame row ++ tail)) [] idx out)
      (data false true f tail row.reverse idx out) := by
  have hpop := RecordPrograms.pop_eval ports (data false false f [] [] idx out)
    v p f true (Encoding.frame row ++ tail) []
  have hread := RecordPrograms.reader_eval ports (data false false f [] [] idx out)
    row tail [] true true f
  simp only [recordState_data, List.append_nil] at hpop hread
  have hc : 1 + (6 * row.length + 4) = 6 * row.length + 5 := by omega
  simpa only [readRecord, atom, RecordPrograms.atom, ports, hc] using hpop.seq hread

theorem clearPayload_eval (v p f : Bool) (src pay idx out : List Bool) :
    Eval clearPayload (2 * pay.length + 3) (data v p f src pay idx out)
      (data false false f src [] idx out) := by
  have h := CallWorkspace.clearOne_eval (1 : Fin 4) (0 : Fin 3) 1
    (data v p f src pay idx out)
  have he : CallWorkspace.clearedOne 1 0 1 (data v p f src pay idx out) =
      data false false f src [] idx out := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, data, readRegs]
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, data]
  rw [he] at h
  exact h

theorem skipRecord_eval (v p f : Bool) (row tail idx out : List Bool) :
    Eval skipRecord (8 * row.length + 8)
      (data v p f (true :: (Encoding.frame row ++ tail)) [] idx out)
      (data false false f tail [] idx out) := by
  have h := (readRecord_eval v p f row tail idx out).seq
    (clearPayload_eval false true f tail row.reverse idx out)
  convert h using 1
  simp only [List.length_reverse]
  omega

theorem emitPayload_eval (v p f : Bool) (src pay idx out : List Bool) :
    Eval emitPayload (3 * pay.length + 3) (data v p f src pay idx out)
      (data false false f src [] idx (pay.reverse ++ out)) := by
  have h := transfer_eval (data v p f src pay idx out) 1 3 0 1 (by decide) (by decide)
  have he : afterTransfer (data v p f src pay idx out) 1 3 0 1 =
      data false false f src [] idx (pay.reverse ++ out) := by
    apply state_ext
    · funext i; fin_cases i <;> simp [afterTransfer, data, readRegs]
    · funext i; fin_cases i <;> simp [afterTransfer, data, StackRoutines.transferStacks]
  rw [he] at h
  exact h

def prefixCost (rows : List (List Bool)) : ℕ :=
  (rows.map (fun row => 8 * row.length + 10)).sum

/-- Every skipped record is parsed and discarded, and every index bit is
actually popped. The failed final guard contributes one transition. -/
theorem skipLoop_eval (prior : List (List Bool)) (row : List Bool)
    (rest : List (List Bool)) (suffix idx out : List Bool) (f : Bool)
    (hlen : idx.length = prior.length) :
    Eval (.seq readIndex skipLoop) (prefixCost prior + 2)
      (data false false f (Encoding.encodeList id (prior ++ row :: rest) ++ suffix)
        [] idx out)
      (data false false f (Encoding.encodeList id (row :: rest) ++ suffix) [] [] out) := by
  induction prior generalizing idx with
  | nil =>
    have hi : idx = [] := List.length_eq_zero_iff.mp hlen
    subst idx
    exact (readIndex_eval false false f _ [] [] out).seq (Eval.while_false rfl)
  | cons first prior ih =>
    cases idx with
    | nil => simp at hlen
    | cons b idx =>
      have hlen' : idx.length = prior.length := by simpa using hlen
      have hi := ih idx hlen'
      generalize hcost : prefixCost prior + 2 = t at hi
      cases hi with
      | @seq _ _ n m _ mid _ hr hl =>
        have hs := skipRecord_eval b true f first
          (Encoding.encodeList id (prior ++ row :: rest) ++ suffix) idx out
        have hs' : Eval skipRecord (8 * first.length + 8)
            (data b true f
              (Encoding.encodeList id ((first :: prior) ++ row :: rest) ++ suffix) [] idx out)
            (data false false f
              (Encoding.encodeList id (prior ++ row :: rest) ++ suffix) [] idx out) := by
          simpa [Encoding.encodeList, List.append_assoc] using hs
        have hp := readIndex_eval false false f
          (Encoding.encodeList id ((first :: prior) ++ row :: rest) ++ suffix) [] (b :: idx) out
        have ht := hp.seq (Eval.while_true rfl (hs'.seq hr) hl)
        convert ht using 1
        simp only [prefixCost, List.map_cons, List.sum_cons] at hcost ⊢
        omega

def program := compiled command 0 3

/-- Complete measured record lookup; output order is restored by an actual
transfer loop. The initial index word is consumed. -/
theorem lookup_trace (prior : List (List Bool)) (row : List Bool)
    (rest : List (List Bool)) (suffix idx out : List Bool) (f : Bool)
    (hlen : idx.length = prior.length) :
    Trace program (prefixCost prior + 9 * row.length + 11)
      ((data false false f (Encoding.encodeList id (prior ++ row :: rest) ++ suffix)
        [] idx out).withPC (some program.entry))
      ((data false false f (Encoding.encodeList id rest ++ suffix) [] [] (row ++ out)).withPC none) := by
  have hs := skipLoop_eval prior row rest suffix idx out f hlen
  have hr := readRecord_eval false false f row (Encoding.encodeList id rest ++ suffix) [] out
  have hr' : Eval readRecord (6 * row.length + 5)
      (data false false f (Encoding.encodeList id (row :: rest) ++ suffix) [] [] out)
      (data false true f (Encoding.encodeList id rest ++ suffix) row.reverse [] out) := by
    simpa [Encoding.encodeList, List.append_assoc] using hr
  have he := emitPayload_eval false true f (Encoding.encodeList id rest ++ suffix)
    row.reverse [] out
  have hre := hr'.seq he
  simp only [List.reverse_reverse] at hre
  generalize hcost : prefixCost prior + 2 = t at hs
  cases hs with
  | @seq _ _ n m _ mid _ hread hloop =>
    have hcmd : Eval command
        (n + (m + ((6 * row.length + 5) + (3 * row.reverse.length + 3))))
        (data false false f (Encoding.encodeList id (prior ++ row :: rest) ++ suffix) [] idx out)
        (data false false f (Encoding.encodeList id rest ++ suffix) [] [] (row ++ out)) :=
      hread.seq (hloop.seq hre)
    have hsum : n + m = prefixCost prior + 2 := hcost.symm
    have htotal : n + (m + ((6 * row.length + 5) + (3 * row.reverse.length + 3))) + 1 =
        prefixCost prior + 9 * row.length + 11 := by
      rw [List.length_reverse]
      omega
    rw [← htotal]
    exact compiled_halt_trace hcmd 0 3

end Sudoku.GreedyIndexLookupProgram
