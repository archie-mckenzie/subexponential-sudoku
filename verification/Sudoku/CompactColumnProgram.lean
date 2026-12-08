import Sudoku.CallWorkspace
import Sudoku.SerializationWire
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-! A fixed compact-index scan. Every record is parsed and every availability
bit is read. The original-variable counter advances only on retained records.
Output is a reversed stream of raw unary index fields, without a list end tag. -/
namespace Sudoku.CompactColumnProgram
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
abbrev Data := State 4 9
abbrev Code := Cmd 4 9
abbrev atom (a : StructuredProgram.Atom 4 9) : Code := .base (.atom a)

def data (v p f hit : Bool) (src pay query work tmp mask counter out lookup : List Bool) : Data :=
  ⟨![v,p,f,hit], ![src,pay,query,work,tmp,mask,counter,out,lookup]⟩

def unary (k : ℕ) : List Bool := List.replicate k true

def field (k : ℕ) : List Bool := true :: Encoding.encodeNat k

def setReg (r : Fin 4) (b : Bool) (d : Data) : Data :=
  ⟨Function.update d.regs r b, d.stacks⟩
def pushReg (s : Fin 9) (r : Fin 4) (d : Data) : Data :=
  ⟨d.regs, Function.update d.stacks s (d.regs r :: d.stacks s)⟩
def popReg (s : Fin 9) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 (d.stacks s).head?, Function.update d.stacks s (d.stacks s).tail⟩

theorem set_eval (r : Fin 4) (b : Bool) (d : Data) :
    Eval (atom (.set r b)) 1 d (setReg r b d) := by
  exact Eval.base (.atom _ _)
theorem push_eval (s : Fin 9) (r : Fin 4) (d : Data) :
    Eval (atom (.push s r)) 1 d (pushReg s r d) := by
  exact Eval.base (.atom _ _)
theorem pop_eval (s : Fin 9) (d : Data) :
    Eval (atom (.pop s 0 1)) 1 d (popReg s d) := by
  have h := Eval.base (StructuredProgram.Eval.atom (.pop s 0 1) d)
  convert h using 1
  cases hxs : d.stacks s <;>
    simp [popReg, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, hxs]

abbrev tag (s : Fin 9) (b : Bool) : Code := .seq (atom (.set 0 b)) (atom (.push s 0))
theorem tag_eval (s : Fin 9) (b : Bool) (d : Data) :
    Eval (tag s b) 2 d (pushReg s 0 (setReg 0 b d)) :=
  (set_eval 0 b d).seq (push_eval s 0 _)

abbrev emitIndex : Code := .seq (tag 7 true)
  (.seq (.call (StackRoutines.copyProgram 6 3 4 0 1))
    (.seq (.call (StackRoutines.transferProgram 3 7 0 1)) (tag 7 false)))

/-- The index is copied as actual unary bits; the source counter is preserved. -/
theorem emitIndex_eval (v p f h : Bool) (src pay query mask out lookup : List Bool) (k : ℕ) :
    Eval emitIndex (10*k+12)
      (data v p f h src pay query [] [] mask (unary k) out lookup)
      (data false false f h src pay query [] [] mask (unary k)
        ((field k).reverse ++ out) lookup) := by
  let d₀ := data v p f h src pay query [] [] mask (unary k) out lookup
  let d₁ := data true p f h src pay query [] [] mask (unary k) (true::out) lookup
  let d₂ := data false false f h src pay query (unary k) [] mask (unary k) (true::out) lookup
  let d₃ := data false false f h src pay query [] [] mask (unary k)
    ((unary k).reverse ++ true::out) lookup
  have h₁ : Eval (tag 7 true) 2 d₀ d₁ := by
    convert tag_eval 7 true d₀ using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [d₀,d₁,data,pushReg,setReg]
  have h₂ : Eval (.call (StackRoutines.copyProgram 6 3 4 0 1)) (7*k+5) d₁ d₂ := by
    have hh := copy_eval d₁ 6 3 4 0 1 (by decide) (by decide) (by decide) (by decide) rfl
    convert hh using 1
    · simp [d₁,data,unary]
    · apply state_ext <;> funext i <;> fin_cases i <;>
        simp [d₁,d₂,data,afterCopy,readRegs,StackRoutines.copyStacks]
  have h₃ : Eval (.call (StackRoutines.transferProgram 3 7 0 1)) (3*k+3) d₂ d₃ := by
    have hh := transfer_eval d₂ 3 7 0 1 (by decide) (by decide)
    convert hh using 1
    · simp [d₂,data,unary]
    · apply state_ext <;> funext i <;> fin_cases i <;>
        simp [d₂,d₃,data,afterTransfer,readRegs,StackRoutines.transferStacks]
  have h₄ := tag_eval 7 false d₃
  have hh := h₁.seq (h₂.seq (h₃.seq h₄))
  convert hh using 1
  · omega
  · apply state_ext <;> funext i <;> fin_cases i <;>
      simp [d₃,data,pushReg,setReg,field,Encoding.encodeNat,unary,List.reverse_append,
        List.append_assoc]

abbrev copyQuery : Code := .call (StackRoutines.copyProgram 2 3 4 0 1)
abbrev restorePayload : Code := .call (StackRoutines.transferProgram 1 8 0 1)
abbrev skipQuery : Code := .call (ArrayPrograms.countedSkipProgram 3 8 4 0 1)
abbrev rememberHit : Code := .ite 0 (atom (.set 3 true)) (atom (.set 3 false))
abbrev clearLookup : Code := .call (StackRoutines.clearProgram 8 0 1)
abbrev retained : Code := .seq (.ite 3 emitIndex (.base .skip)) (tag 6 true)
abbrev select : Code := .seq (atom (.pop 5 0 1)) (.ite 0 retained (.base .skip))
abbrev reset : Code := .seq (atom (.set 0 false))
  (.seq (atom (.set 1 true)) (atom (.set 3 false)))
abbrev lookup : Code := .seq restorePayload (.seq copyQuery (.seq skipQuery
  (.seq (atom (.pop 8 0 1)) (.seq rememberHit clearLookup))))
abbrev callback : Code := .seq lookup (.seq select reset)

def columnBit (q : ℕ) (row : List Bool) : Bool := (row.drop q).head?.getD false

theorem restorePayload_eval (v p f h : Bool) (src row query mask counter out : List Bool) :
    Eval restorePayload (3*row.length+3)
      (data v p f h src row.reverse query [] [] mask counter out [])
      (data false false f h src [] query [] [] mask counter out row) := by
  have hh := transfer_eval
    (data v p f h src row.reverse query [] [] mask counter out []) 1 8 0 1
    (by decide) (by decide)
  have he : afterTransfer (data v p f h src row.reverse query [] [] mask counter out [])
      1 8 0 1 = data false false f h src [] query [] [] mask counter out row := by
    apply state_ext <;> funext i <;> fin_cases i <;>
      simp [data,afterTransfer,readRegs,StackRoutines.transferStacks]
  rw [he] at hh
  simpa [data] using hh

theorem copyQuery_eval (v p f h : Bool) (src row query mask counter out : List Bool) :
    Eval copyQuery (7*query.length+5)
      (data v p f h src [] query [] [] mask counter out row)
      (data false false f h src [] query query [] mask counter out row) := by
  have hh := copy_eval (data v p f h src [] query [] [] mask counter out row)
    2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) rfl
  have he : afterCopy (data v p f h src [] query [] [] mask counter out row) 2 3 0 1 =
      data false false f h src [] query query [] mask counter out row := by
    apply state_ext <;> funext i <;> fin_cases i <;>
      simp [data,afterCopy,readRegs,StackRoutines.copyStacks]
  rw [he] at hh
  simpa [data] using hh

theorem skipQuery_eval (v p f h : Bool) (src segment rest query mask counter out : List Bool)
    (hlen : query.length = segment.length) :
    Eval skipQuery (6*segment.length+5)
      (data v p f h src [] query query [] mask counter out (segment++rest))
      (data false false f h src [] query [] [] mask counter out rest) := by
  apply Eval.call
  have ht := ArrayPrograms.countedSkipProgram_trace (r:=4) (s:=9) 3 8 4 0 1
    (by decide) (by decide) (by decide) (by decide) segment rest query
    (data v p f h src [] query query [] mask counter out (segment++rest)).regs
    (data v p f h src [] query query [] mask counter out (segment++rest)).stacks
    rfl rfl hlen rfl
  have hh := StackRoutines.halt_after_trace _ ht 6 rfl rfl
  have hregs : readRegs
      (data v p f h src [] query query [] mask counter out (segment++rest)).regs 0 1 none =
      (data false false f h src [] query [] [] mask counter out rest).regs := by
    funext i; fin_cases i <;> simp [data,readRegs]
  have hstacks : ArrayPrograms.countedSkipStacks 3 8 rest
      (data v p f h src [] query query [] mask counter out (segment++rest)).stacks =
      (data false false f h src [] query [] [] mask counter out rest).stacks := by
    funext i; fin_cases i <;> simp [data,ArrayPrograms.countedSkipStacks]
  simpa only [ArrayPrograms.countedSkipResult,StructuredProgram.State.withPC,
    hregs,hstacks,Nat.add_assoc] using hh

theorem rememberHit_eval (v p f h : Bool) (src row query mask counter out : List Bool) :
    Eval rememberHit 2 (data v p f h src [] query [] [] mask counter out row)
      (data v p f v src [] query [] [] mask counter out row) := by
  cases v with
  | false =>
    apply Eval.ite_false rfl
    convert set_eval 3 false (data false p f h src [] query [] [] mask counter out row) using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [data,setReg]
  | true =>
    apply Eval.ite_true rfl
    convert set_eval 3 true (data true p f h src [] query [] [] mask counter out row) using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [data,setReg]

theorem clearLookup_eval (v p f h : Bool) (src row query mask counter out : List Bool) :
    Eval clearLookup (2*row.length+3)
      (data v p f h src [] query [] [] mask counter out row)
      (data false false f h src [] query [] [] mask counter out []) := by
  have hh := CallWorkspace.clearOne_eval (8:Fin 9) (0:Fin 4) 1
    (data v p f h src [] query [] [] mask counter out row)
  have he : CallWorkspace.clearedOne 8 0 1
      (data v p f h src [] query [] [] mask counter out row) =
      data false false f h src [] query [] [] mask counter out [] := by
    apply state_ext <;> funext i <;> fin_cases i <;>
      simp [CallWorkspace.clearedOne,data,readRegs,StackRoutines.clearStacks]
  rw [he] at hh
  simpa [CallWorkspace.clearOne,clearLookup,data] using hh

theorem lookup_eval (src row query mask counter out : List Bool) (f h : Bool)
    (hq : query.length ≤ row.length) :
    ∃ t, t ≤ 13*query.length+5*row.length+19 ∧
      Eval lookup t (data false true f h src row.reverse query [] [] mask counter out [])
        (data false false f (columnBit query.length row) src [] query [] [] mask counter out []) := by
  let front := row.take query.length
  let rest := row.drop query.length
  have hf : front.length = query.length := by simp [front,List.length_take,Nat.min_eq_left hq]
  have he : front++rest=row := List.take_append_drop _ _
  have h₁ := restorePayload_eval false true f h src row query mask counter out
  have h₂ := copyQuery_eval false false f h src row query mask counter out
  have h₃ := skipQuery_eval false false f h src front rest query mask counter out hf.symm
  rw [he] at h₃
  have h₄ : Eval (atom (.pop 8 0 1)) 1
      (data false false f h src [] query [] [] mask counter out rest)
      (data (rest.head?.getD false) rest.head?.isSome f h
        src [] query [] [] mask counter out rest.tail) := by
    convert pop_eval 8 (data false false f h src [] query [] [] mask counter out rest) using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [popReg,data,readRegs]
  have h₅ := rememberHit_eval (rest.head?.getD false) rest.head?.isSome f h
    src rest.tail query mask counter out
  have h₆ := clearLookup_eval (rest.head?.getD false) rest.head?.isSome f
    (rest.head?.getD false) src rest.tail query mask counter out
  refine ⟨_, ?_, h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))⟩
  have hh : rest.tail.length ≤ row.length := by simp [rest,List.length_drop]
  omega

def outStep (hit keep : Bool) (k : ℕ) (out : List Bool) : List Bool :=
  if keep && hit then (field k).reverse ++ out else out

theorem retained_eval (p f hit : Bool) (src query mask out : List Bool) (k : ℕ) :
    Eval retained ((if hit then 10*k+13 else 1)+2)
      (data true p f hit src [] query [] [] mask (unary k) out [])
      (data true (if hit then false else p) f hit src [] query [] [] mask (unary (k+1))
        (outStep hit true k out) []) := by
  cases hit with
  | false =>
    change Eval retained (1 + 2) _ _
    have h₁ : Eval (.ite 3 emitIndex (.base .skip)) 1
        (data true p f false src [] query [] [] mask (unary k) out [])
        (data true p f false src [] query [] [] mask (unary k) out []) :=
      Eval.ite_false rfl (Eval.base (.skip _))
    have hh := h₁.seq (tag_eval 6 true _)
    convert hh using 1
    apply state_ext <;> funext i <;> fin_cases i <;>
      simp [data,pushReg,setReg,unary,outStep,List.replicate_succ]
  | true =>
    change Eval retained ((10 * k + 13) + 2) _ _
    have h₁ : Eval (.ite 3 emitIndex (.base .skip)) (10*k+13)
        (data true p f true src [] query [] [] mask (unary k) out [])
        (data false false f true src [] query [] [] mask (unary k)
          ((field k).reverse ++ out) []) :=
      Eval.ite_true rfl (emitIndex_eval true p f true src [] query mask out [] k)
    have hh := h₁.seq (tag_eval 6 true _)
    convert hh using 1
    apply state_ext <;> funext i <;> fin_cases i <;>
      simp [data,pushReg,setReg,unary,outStep,List.replicate_succ]

theorem reset_eval (v p f h : Bool) (src query mask counter out : List Bool) :
    Eval reset 3 (data v p f h src [] query [] [] mask counter out [])
      (data false true f false src [] query [] [] mask counter out []) := by
  have hh := (set_eval 0 false (data v p f h src [] query [] [] mask counter out [])).seq
    ((set_eval 1 true _).seq (set_eval 3 false _))
  convert hh using 1
  apply state_ext <;> funext i <;> fin_cases i <;> simp [data,setReg]

/-- `mask.head?` is intentionally total: malformed short masks simply reject
remaining records. Valid masks are consumed one bit per candidate. -/
theorem callback_eval (src row query mask out : List Bool) (k : ℕ) (f : Bool)
    (hq : query.length ≤ row.length) :
    ∃ t, t ≤ 13*query.length+5*row.length+10*k+40 ∧
      Eval callback t
        (data false true f false src row.reverse query [] [] mask (unary k) out [])
        (data false true f false src [] query [] [] mask.tail
          (unary (k+(mask.head?.getD false).toNat))
          (outStep (columnBit query.length row) (mask.head?.getD false) k out) []) := by
  obtain ⟨t, ht, hlookup⟩ := lookup_eval src row query mask (unary k) out f false hq
  let hit := columnBit query.length row
  let keep := mask.head?.getD false
  have hp : Eval (atom (.pop 5 0 1)) 1
      (data false false f hit src [] query [] [] mask (unary k) out [])
      (data keep mask.head?.isSome f hit src [] query [] [] mask.tail (unary k) out []) := by
    convert pop_eval 5 (data false false f hit src [] query [] [] mask (unary k) out []) using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [data,popReg,readRegs,keep]
  cases hk : keep with
  | false =>
    have hr : Eval (.ite 0 retained (.base .skip)) 1
        (data keep mask.head?.isSome f hit src [] query [] [] mask.tail (unary k) out [])
        (data false mask.head?.isSome f hit src [] query [] [] mask.tail (unary k) out []) := by
      rw [hk]; exact Eval.ite_false rfl (Eval.base (.skip _))
    have hh := hlookup.seq ((hp.seq hr).seq (reset_eval false mask.head?.isSome f hit
      src query mask.tail (unary k) out))
    refine ⟨_, ?_, by simpa [keep,hit,outStep,hk] using hh⟩
    omega
  | true =>
    have hr := retained_eval mask.head?.isSome f hit src query mask.tail out k
    have hr' : Eval (.ite 0 retained (.base .skip))
        (((if hit then 10*k+13 else 1)+2)+1)
        (data keep mask.head?.isSome f hit src [] query [] [] mask.tail (unary k) out [])
        (data true (if hit then false else mask.head?.isSome) f hit src [] query [] []
          mask.tail (unary (k+1)) (outStep hit true k out) []) := by
      rw [hk]; exact Eval.ite_true rfl hr
    have hh := hlookup.seq ((hp.seq hr').seq
      (reset_eval true (if hit then false else mask.head?.isSome) f hit
        src query mask.tail (unary (k+1)) (outStep hit true k out)))
    refine ⟨_, ?_, by simpa [keep,hit,outStep,hk] using hh⟩
    split <;> omega


/-- Compact original-variable indices in candidate-record order. Missing mask
bits reject the remaining records, so the executable scan is total. -/
def scan (q : ℕ) : ℕ → List (List Bool) → List Bool → List ℕ
  | _, [], _ => []
  | k, row::rows, mask =>
      let keep := mask.head?.getD false
      let rest := scan q (k+keep.toNat) rows mask.tail
      if keep && columnBit q row then k::rest else rest

def entryPrefix (indices : List ℕ) : List Bool := (indices.map field).flatten

def retainedCount : List (List Bool) → List Bool → ℕ
  | [], _ => 0
  | _::rows, mask => (mask.head?.getD false).toNat + retainedCount rows mask.tail

theorem retainedCount_le (rows : List (List Bool)) (mask : List Bool) :
    retainedCount rows mask ≤ rows.length := by
  induction rows generalizing mask with
  | nil => simp [retainedCount]
  | cons row rows ih =>
    have hh := ih mask.tail
    cases hb : mask.head?.getD false <;> simp [retainedCount,hb] <;> omega

theorem retainedCount_eq (rows : List (List Bool)) (mask : List Bool)
    (hlen : mask.length = rows.length) : retainedCount rows mask = mask.count true := by
  induction rows generalizing mask with
  | nil => have hm : mask=[] := List.length_eq_zero_iff.mp hlen; subst mask; rfl
  | cons row rows ih =>
    cases mask with
    | nil => simp at hlen
    | cons b mask =>
      have ht : mask.length=rows.length := by simpa using hlen
      cases b <;> simp [retainedCount,ih mask ht,List.count_cons,Nat.add_comm]

/-- The sum below charges parsing, callback instructions and loop bookkeeping. -/
def loopBudget (q k : ℕ) : List (List Bool) → ℕ
  | [] => 1
  | row::rows => 13*q + 11*row.length + 10*k + 47 + loopBudget q (k+1) rows

theorem loopBudget_mono (q : ℕ) (rows : List (List Bool)) (a b : ℕ)
    (hab : a ≤ b) : loopBudget q a rows ≤ loopBudget q b rows := by
  induction rows generalizing a b with
  | nil => simp [loopBudget]
  | cons row rows ih =>
    have hh := ih (a+1) (b+1) (by omega)
    simp only [loopBudget]
    omega

def ports : RecordPrograms.Ports 4 9 where
  tag:=0
  present:=1
  found:=2
  source:=0
  payload:=1
  tag_ne_present:=by decide
  found_ne_tag:=by decide
  found_ne_present:=by decide
  source_ne_payload:=by decide

abbrev command : Code := RecordPrograms.iterate ports callback
abbrev program := compiled command 0 7

def listTag : List (List Bool) → Bool | []=>false | _::_=>true
def afterTag : List (List Bool) → List Bool → List Bool
  | [], suffix=>suffix
  | row::rows,suffix=>Encoding.frame row ++ Encoding.encodeList id rows ++ suffix

private theorem recordState_data (v p f hit : Bool) (src pay query mask counter out : List Bool) :
    RecordPrograms.state ports (data false false false hit [] [] query [] [] mask counter out [])
      v p f src pay = data v p f hit src pay query [] [] mask counter out [] := by
  apply state_ext <;> funext i <;> fin_cases i <;> simp [RecordPrograms.state,ports,data]

private theorem readTag_eval (rows : List (List Bool)) (suffix query mask counter out : List Bool)
    (v p f : Bool) :
    Eval (atom (.pop 0 0 1)) 1
      (data v p f false (Encoding.encodeList id rows++suffix) [] query [] [] mask counter out [])
      (data (listTag rows) true f false (afterTag rows suffix) [] query [] [] mask counter out []) := by
  have hh := pop_eval 0
    (data v p f false (Encoding.encodeList id rows++suffix) [] query [] [] mask counter out [])
  convert hh using 1
  apply state_ext <;> funext i <;> fin_cases i <;> cases rows <;>
    simp [popReg,data,Encoding.encodeList,listTag,afterTag,readRegs,List.append_assoc]

private theorem readRecord_eval (row : List Bool) (rows : List (List Bool))
    (suffix query mask counter out : List Bool) :
    Eval (RecordPrograms.reader ports) (6*row.length+4)
      (data true true false false (afterTag (row::rows) suffix) [] query [] [] mask counter out [])
      (data false true false false (Encoding.encodeList id rows++suffix)
        row.reverse query [] [] mask counter out []) := by
  have hh := RecordPrograms.reader_eval ports
    (data false false false false [] [] query [] [] mask counter out [])
    row (Encoding.encodeList id rows++suffix) [] true true false
  simpa [recordState_data,afterTag,List.append_assoc] using hh

private theorem scan_step_output (q k : ℕ) (row : List Bool) (rows : List (List Bool))
    (mask out : List Bool) :
    (entryPrefix (scan q (k+(mask.head?.getD false).toNat) rows mask.tail)).reverse ++
      outStep (columnBit q row) (mask.head?.getD false) k out =
        (entryPrefix (scan q k (row::rows) mask)).reverse ++ out := by
  cases hm : mask.head?.getD false <;> cases hb : columnBit q row <;>
    simp [scan,entryPrefix,outStep,hm,hb,List.reverse_append,List.append_assoc]

/-- The fixed parser loop emits exactly the compact retained indices. -/
theorem loop_eval (rows : List (List Bool)) (suffix query mask out : List Bool) (k : ℕ)
    (valid : ∀ row∈rows, query.length≤row.length) :
    ∃ t, t≤loopBudget query.length k rows ∧
      Eval (RecordPrograms.loop ports callback) t
        (data (listTag rows) true false false (afterTag rows suffix) [] query [] [] mask (unary k) out [])
        (data false true false false suffix [] query [] [] (mask.drop rows.length)
          (unary (k+retainedCount rows mask))
          ((entryPrefix (scan query.length k rows mask)).reverse++out) []) := by
  induction rows generalizing mask k out with
  | nil =>
    refine ⟨1,le_rfl,?_⟩
    simpa [RecordPrograms.loop,RecordPrograms.body,ports,
      listTag,afterTag,retainedCount,entryPrefix,scan] using
      (Eval.while_false (show
        (data false true false false suffix [] query [] [] mask (unary k) out []).regs 0=false from rfl))
  | cons row rows ih =>
    let keep := mask.head?.getD false
    let middleOut := outStep (columnBit query.length row) keep k out
    have hv := valid row (by simp)
    have htvalid : ∀ r∈rows, query.length≤r.length := fun r hr=>valid r (by simp [hr])
    obtain ⟨t,ht,hc⟩ := callback_eval (Encoding.encodeList id rows++suffix) row query mask out k false hv
    obtain ⟨s,hs,hl⟩ := ih mask.tail middleOut (k+keep.toNat) htvalid
    have hp := readTag_eval rows suffix query mask.tail (unary (k+keep.toNat)) middleOut false true false
    have hbranch : Eval (.ite ports.found (RecordPrograms.atom (.set ports.tag false))
        (RecordPrograms.atom (.pop ports.source ports.tag ports.present))) 2
        (data false true false false (Encoding.encodeList id rows++suffix) [] query [] []
          mask.tail (unary (k+keep.toNat)) middleOut [])
        (data (listTag rows) true false false (afterTag rows suffix) [] query [] []
          mask.tail (unary (k+keep.toNat)) middleOut []) := Eval.ite_false rfl hp
    have hr := readRecord_eval row rows suffix query mask (unary k) out
    have hb := hr.seq (hc.seq hbranch)
    have hall := Eval.while_true (show
      (data true true false false (afterTag (row::rows) suffix) [] query [] [] mask (unary k) out []).regs 0=true from rfl)
      hb hl
    have hdrop : mask.tail.drop rows.length=mask.drop (rows.length+1) := by
      cases mask <;> simp
    have hout := scan_step_output query.length k row rows mask out
    refine ⟨_, ?_, by simpa only [RecordPrograms.loop,RecordPrograms.body,ports,listTag,
      retainedCount,List.length_cons,hdrop,Nat.add_assoc,
      ← hout,keep,middleOut] using hall⟩
    have hmono : loopBudget query.length (k+keep.toNat) rows ≤
          loopBudget query.length (k+1) rows := by
      have hle : k+keep.toNat≤k+1 := by cases keep <;> simp
      exact loopBudget_mono _ _ _ _ hle
    simp only [loopBudget]
    omega

/-- Scan entry with no free parser initialization. All named work stacks are
empty again; only the compact counter and reversed output accumulate. -/
theorem command_eval (rows : List (List Bool)) (suffix query mask out : List Bool) (k : ℕ)
    (valid : ∀ row∈rows, query.length≤row.length) :
    ∃ t, t≤loopBudget query.length k rows+2 ∧
      Eval command t
        (data false false false false (Encoding.encodeList id rows++suffix)
          [] query [] [] mask (unary k) out [])
        (data false true false false suffix [] query [] [] (mask.drop rows.length)
          (unary (k+retainedCount rows mask))
          ((entryPrefix (scan query.length k rows mask)).reverse++out) []) := by
  obtain ⟨t,ht,hl⟩ := loop_eval rows suffix query mask out k valid
  have hp := readTag_eval rows suffix query mask (unary k) out false false false
  have hs : Eval (RecordPrograms.atom (.set ports.found false)) 1
      (data false false false false (Encoding.encodeList id rows++suffix)
        [] query [] [] mask (unary k) out [])
      (data false false false false (Encoding.encodeList id rows++suffix)
        [] query [] [] mask (unary k) out []) := by
    change Eval (atom (.set 2 false)) 1 _ _
    convert set_eval 2 false (data false false false false (Encoding.encodeList id rows++suffix)
      [] query [] [] mask (unary k) out []) using 1
    apply state_ext <;> funext i <;> fin_cases i <;> simp [data,setReg]
  exact ⟨_,by omega,hs.seq (hp.seq hl)⟩

theorem loopBudget_le (w q k : ℕ) (rows : List (List Bool))
    (hw : ∀ row∈rows, row.length≤w) :
    loopBudget q k rows ≤
      (rows.length+1)*(13*q+11*w+10*k+10*rows.length+48) := by
  induction rows generalizing k with
  | nil => simp [loopBudget]
  | cons row rows ih =>
    have hr := hw row (by simp)
    have hi := ih (k+1) (fun r h=>hw r (by simp [h]))
    simp only [loopBudget,List.length_cons]
    nlinarith

/-- A deliberately loose polynomial bound for composition in the outer loop. -/
theorem scan_run (w : ℕ) (rows : List (List Bool)) (query mask out : List Bool) (k : ℕ)
    (valid : ∀ row∈rows, query.length≤row.length)
    (width : ∀ row∈rows, row.length≤w) (lengths : mask.length=rows.length) :
    ∃ t, t≤100*(rows.length+1)*(query.length+w+k+rows.length+1) ∧
      Eval command t
        (data false false false false (Encoding.encodeList id rows)
          [] query [] [] mask (unary k) out [])
        (data false true false false [] [] query [] [] []
          (unary (k+mask.count true))
          ((entryPrefix (scan query.length k rows mask)).reverse++out) []) := by
  obtain ⟨t,ht,hr⟩ := command_eval rows [] query mask out k valid
  have hb := loopBudget_le w query.length k rows width
  refine ⟨t,?_,?_⟩
  · nlinarith
  · simpa [retainedCount_eq rows mask lengths,←lengths] using hr

/-- The concrete scanner compiles once to a fixed instruction table. -/
theorem scan_runsIn (w : ℕ) (rows : List (List Bool)) (query mask out : List Bool) (k : ℕ)
    (valid : ∀ row∈rows, query.length≤row.length)
    (width : ∀ row∈rows, row.length≤w) (lengths : mask.length=rows.length) :
    RunsIn program (100*(rows.length+1)*(query.length+w+k+rows.length+1)+1)
      ((data false false false false (Encoding.encodeList id rows)
        [] query [] [] mask (unary k) out []).withPC (some program.entry))
      ((data false true false false [] [] query [] [] []
        (unary (k+mask.count true))
        ((entryPrefix (scan query.length k rows mask)).reverse++out) []).withPC none) := by
  obtain ⟨t,ht,hr⟩:=scan_run w rows query mask out k valid width lengths
  exact ⟨t+1,by omega,compiled_halt_trace hr 0 7⟩


/-- Semantic compaction preserves input order and drops rejected records. -/
def retainedRows : List (List Bool) → List Bool → List (List Bool)
  | [], _ => []
  | row::rows, mask =>
      if mask.head?.getD false then row::retainedRows rows mask.tail
      else retainedRows rows mask.tail

def positions (q : ℕ) : ℕ → List (List Bool) → List ℕ
  | _, [] => []
  | k,row::rows => if columnBit q row then k::positions q (k+1) rows
      else positions q (k+1) rows

theorem scan_compact (q k : ℕ) (rows : List (List Bool)) (mask : List Bool) :
    scan q k rows mask = positions q k (retainedRows rows mask) := by
  induction rows generalizing k mask with
  | nil => rfl
  | cons row rows ih =>
    cases hm : mask.head?.getD false <;> cases hb : columnBit q row <;>
      simp [scan,retainedRows,positions,hm,hb,ih]

theorem retainedRows_length (rows : List (List Bool)) (mask : List Bool) :
    (retainedRows rows mask).length=retainedCount rows mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row rows ih =>
    cases hm : mask.head?.getD false <;> simp [retainedRows,retainedCount,hm,ih,Nat.add_comm]

theorem positions_lower (q k : ℕ) (rows : List (List Bool)) (j : ℕ)
    (hj : j∈positions q k rows) : k≤j := by
  induction rows generalizing k with
  | nil => simp [positions] at hj
  | cons row rows ih =>
    cases hb : columnBit q row with
    | false => have hh:=ih (k+1) (by simpa [positions,hb] using hj); omega
    | true =>
      simp only [positions,hb,↓reduceIte,List.mem_cons] at hj
      rcases hj with rfl|hj
      · omega
      · have hh:=ih (k+1) hj; omega

theorem positions_lt (q k : ℕ) (rows : List (List Bool)) (j : ℕ)
    (hj : j∈positions q k rows) : j<k+rows.length := by
  induction rows generalizing k with
  | nil => simp [positions] at hj
  | cons row rows ih =>
    cases hb : columnBit q row with
    | false => have hh:=ih (k+1) (by simpa [positions,hb] using hj); simp only [List.length_cons]; omega
    | true =>
      simp only [positions,hb,↓reduceIte,List.mem_cons] at hj
      rcases hj with rfl|hj
      · simp
      · have hh:=ih (k+1) hj; simp only [List.length_cons]; omega

theorem positions_sorted (q k : ℕ) (rows : List (List Bool)) :
    (positions q k rows).Pairwise (·<·) := by
  induction rows generalizing k with
  | nil => simp [positions]
  | cons row rows ih =>
    cases hb : columnBit q row with
    | false => simpa [positions,hb] using ih (k+1)
    | true =>
      simp only [positions,hb,↓reduceIte,List.pairwise_cons]
      exact ⟨fun j hj => Nat.lt_of_lt_of_le (by omega) (positions_lower q (k+1) rows j hj), ih (k+1)⟩

theorem scan_bound (q k : ℕ) (rows : List (List Bool)) (mask : List Bool) (j : ℕ)
    (hj : j∈scan q k rows mask) : k≤j ∧ j<k+retainedCount rows mask := by
  rw [scan_compact] at hj
  exact ⟨positions_lower q k _ j hj,by simpa [retainedRows_length] using positions_lt q k _ j hj⟩

theorem scan_sorted (q k : ℕ) (rows : List (List Bool)) (mask : List Bool) :
    (scan q k rows mask).Pairwise (·<·) := by
  rw [scan_compact]; exact positions_sorted _ _ _

/-- Uniform execution on the upstream primitive bit machine. -/
theorem scan_primitive (w : ℕ) (rows : List (List Bool)) (query mask out : List Bool) (k : ℕ)
    (valid : ∀ row∈rows, query.length≤row.length)
    (width : ∀ row∈rows, row.length≤w) (lengths : mask.length=rows.length) :
    Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (100*(rows.length+1)*(query.length+w+k+rows.length+1)+1))
      (primitiveCfg program ((data false false false false (Encoding.encodeList id rows)
        [] query [] [] mask (unary k) out []).withPC (some program.entry)))
      (primitiveCfg program ((data false true false false [] [] query [] [] []
        (unary (k+mask.count true))
        ((entryPrefix (scan query.length k rows mask)).reverse++out) []).withPC none)) :=
  primitive_execution program (scan_runsIn w rows query mask out k valid width lengths)

end Sudoku.CompactColumnProgram
