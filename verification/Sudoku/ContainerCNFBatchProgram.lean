import Sudoku.CompactIncidenceProgram
import Sudoku.RowClauseProgramBinding
import Sudoku.CanonicalCNFProgram
import Sudoku.ContainerMaskInput
import Sudoku.FramedWordEmitter
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-!
The concrete container-to-SAT mapper. Its four leaf calls are fixed programs:
compact incidence construction, sequential-counter clause production,
canonical CNF serialization, and escaped-word framing. Static unweighted
candidate records and the requirement width are preserved on separate ports.
-/
namespace Sudoku.ContainerCNFBatchProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives SerializationWire

abbrev Data := State 18 64
abbrev Code := Cmd 18 64

def data (tag present found : Bool)
    (source payload family width batch : List Bool) : Data :=
  ⟨fun i => if i = 15 then tag else if i = 16 then present else if i = 17 then found else false,
   fun i => if i = 40 then source else if i = 41 then payload else if i = 42 then family
     else if i = 43 then width else if i = 44 then batch else []⟩

def wordState (d : Data) (port : Fin 64) (word : List Bool) : Data :=
  ⟨d.regs, Function.update d.stacks port word⟩

def compactRegs : Fin 4 → Fin 18 := Fin.castAdd 14
def compactStacks : Fin 14 → Fin 64 := ![0,1,2,3,4,5,6,7,8,9,41,11,12,13]
def rowRegs : Fin 2 → Fin 18 := Fin.castAdd 16
def rowStacks : Fin 8 → Fin 64 := ![13,15,2,3,4,5,6,7]
def canonicalRegs : Fin 15 → Fin 18 := Fin.castAdd 3
def canonicalStacks : Fin 40 → Fin 64 := Fin.castAdd 24

theorem compactRegs_injective : Function.Injective compactRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 18 => k.val) h
theorem compactStacks_injective : Function.Injective compactStacks := by decide
theorem rowRegs_injective : Function.Injective rowRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 18 => k.val) h
theorem rowStacks_injective : Function.Injective rowStacks := by decide
theorem canonicalRegs_injective : Function.Injective canonicalRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 18 => k.val) h
theorem canonicalStacks_injective : Function.Injective canonicalStacks := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 64 => k.val) h

abbrev copyFamily : Code := .call (StackRoutines.copyProgram 42 9 45 0 1)
abbrev copyWidth : Code := .call (StackRoutines.copyProgram 43 11 45 0 1)
abbrev compactCall : Code := .call (ProgramLinking.liftProgram
  CompactIncidenceProgram.program compactRegs compactStacks)
abbrev rowCall : Code := .call (ProgramLinking.liftProgram RowClauseProgram.program rowRegs rowStacks)
abbrev canonicalCall : Code := .call (ProgramLinking.liftProgram
  CanonicalCNFProgram.program canonicalRegs canonicalStacks)
abbrev emitCall : Code := .call (FramedWordEmitter.program 0 1 44 0 1)

/-- Every invoked table and every port map is fixed before input is supplied. -/
abbrev leaf : Code := .seq copyFamily (.seq copyWidth
  (.seq compactCall (.seq rowCall (.seq canonicalCall emitCall))))

def ports : RecordPrograms.Ports 18 64 where
  tag := 15
  present := 16
  found := 17
  source := 40
  payload := 41
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

abbrev scan : Code := RecordPrograms.iterate ports leaf
abbrev resetFlags : Code := RegisterResetProgram.clear [15,16,17]
abbrev command : Code := .seq scan resetFlags
abbrev program := compiled command 40 44

def leafRows (width : ℕ) (records : List (List Bool)) (mask : List Bool) : List (List ℕ) :=
  CompactIncidenceProgram.rows width records mask
def leafVariables (width : ℕ) (records : List (List Bool)) (mask : List Bool) : ℕ :=
  RowClauseProgram.finalBase (mask.count true) (leafRows width records mask)
def leafCodes (width : ℕ) (records : List (List Bool)) (mask : List Bool) : List (List ℕ) :=
  RowClauseProgram.emitRows (mask.count true) (leafRows width records mask)
def leafWord (width : ℕ) (records : List (List Bool)) (mask : List Bool) : List Bool :=
  serialized (leafVariables width records mask)
    (CanonicalClauseEnumeration.selected (2 * leafVariables width records mask)
      (leafCodes width records mask))

/-- The concrete native word is the exact upstream encoding of the explicit
prefix-indexed formula. The premises identify data, rather than supply a
machine, sorting oracle, or execution theorem. -/
theorem leafWord_eq_encode {n m : ℕ} (width : ℕ) (records : List (List Bool))
    (mask : List Bool) (incidence : Fin n → List (Fin m))
    (hm : mask.count true = m)
    (hrows : leafRows width records mask = RowClauseProgram.rowNumbers incidence) :
    leafWord width records mask = Encoding.encodeCNF (ExplicitCNFIndices.encode incidence) := by
  have hv : leafVariables width records mask = ExplicitCNFIndices.variableCount incidence := by
    rw [leafVariables,hm,hrows,RowClauseProgram.finalBase_rowNumbers]
  have hc : leafCodes width records mask = ExplicitCNFSorted.sortedCodes incidence := by
    rw [leafCodes,hm,hrows,RowClauseProgram.emitRows_rowNumbers]
  have hsem : ((ExplicitCNFSorted.sortedCodes incidence).map List.toFinset).toFinset =
      (ExplicitCNFIndices.encode incidence).image (fun C => C.image Encoding.literalCode) := by
    rw [ExplicitCNFSorted.sortedCodes_eq]
    simpa only [List.map_map,Function.comp_def,Finset.sort_toFinset] using
      ExplicitCNFClauses.codes_semantics incidence
  unfold leafWord
  rw [hv,hc,CanonicalClauseEnumeration.selected_eq_cnfNumbers
    (ExplicitCNFIndices.encode incidence) (ExplicitCNFSorted.sortedCodes incidence)
      (ExplicitCNFSorted.sortedCodes_width incidence)
      (ExplicitCNFSorted.mem_sortedCodes_lt incidence) hsem]
  exact serialized_canonical _

def rowWireBound (width candidates : ℕ) : ℕ :=
  candidates + 2 + width * (candidates * (candidates + 2) + 2)
def rowTimeBound (width candidates : ℕ) : ℕ :=
  1000 * (rowWireBound width candidates + 1) ^ 2
def clauseWireBound (width candidates : ℕ) : ℕ :=
  rowWireBound width candidates + rowTimeBound width candidates
def canonicalTimeBound (width candidates : ℕ) : ℕ :=
  6000000 * (clauseWireBound width candidates + 1) ^ 5
def satWordBound (width candidates : ℕ) : ℕ :=
  clauseWireBound width candidates + canonicalTimeBound width candidates

/-- A fixed polynomial in candidate count and requirement width, valid for
every retained mask of the supplied length. -/
def leafBudget (width candidates : ℕ) : ℕ :=
  7 * (candidates * (2 * width + 2) + 1) + 7 * width + 10 +
    (CompactIncidenceProgram.instructionBound width candidates + 1) +
    rowTimeBound width candidates + canonicalTimeBound width candidates +
    7 * satWordBound width candidates + 6

def batchWords (width : ℕ) (records : List (List Bool)) (containers : List (List Bool)) :
    List (List Bool) := containers.reverse.map (fun bits => leafWord width records bits.reverse)
def batchWire (width : ℕ) (records : List (List Bool)) (containers : List (List Bool)) : List Bool :=
  (batchWords width records containers).flatMap FramedWordParser.wire

@[simp] theorem batchWords_length (width : ℕ) (records containers : List (List Bool)) :
    (batchWords width records containers).length = containers.length := by
  simp [batchWords]

private theorem terminal_dataBits {r s l : ℕ} (p : Program r s l) (word : List Bool) :
    dataBits (terminal p word) = word.length := by
  simp only [dataBits, stackBits]
  have lengths (k : Fin s) : (if k = p.outputStack then word else []).length =
      if k = p.outputStack then word.length else 0 := by split_ifs <;> rfl
  simp_rw [lengths]
  simp

theorem rowWire_length_le (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hm : mask.length = records.length) :
    (CompactIncidenceProgram.wire width records mask).length ≤
      rowWireBound width records.length := by
  have hp := CompactIncidenceProgram.rowsPrefix_length_le 0 width records mask
  have hc : mask.count true ≤ records.length := by
    simpa [hm] using (List.count_le_length (a := true) (l := mask))
  simp only [CompactIncidenceProgram.wire, List.length_append, Encoding.length_encodeNat,
    CompactIncidenceProgram.rawRows_eq_prefix, List.length_singleton,
    CompactIncidenceProgram.rows, rowWireBound]
  omega

theorem rowTime_le (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hm : mask.length = records.length) :
    RowClauseProgram.instructionCost (mask.count true) (leafRows width records mask) + 1 ≤
      rowTimeBound width records.length := by
  have h := RowClauseProgram.instructionCost_bound (mask.count true) (leafRows width records mask)
  refine h.trans ?_
  unfold rowTimeBound
  gcongr
  simpa only [CompactIncidenceProgram.wire, rawCNF, leafRows] using
    rowWire_length_le width records mask hm

theorem clauseWire_length_le (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hm : mask.length = records.length) :
    (rawCNF (leafVariables width records mask) (leafCodes width records mask)).length ≤
      clauseWireBound width records.length := by
  have h := trace_dataBits RowClauseProgram.program
    (RowClauseProgram.trace (mask.count true) (leafRows width records mask))
  rw [initial_dataBits, terminal_dataBits] at h
  have hin := rowWire_length_le width records mask hm
  have ht := rowTime_le width records mask hm
  change (rawCNF (leafVariables width records mask) (leafCodes width records mask)).length ≤
    (rawCNF (mask.count true) (leafRows width records mask)).length +
      (RowClauseProgram.instructionCost (mask.count true) (leafRows width records mask) + 1) at h
  change (rawCNF (mask.count true) (leafRows width records mask)).length ≤ _ at hin
  unfold clauseWireBound
  omega

theorem canonicalTime_le (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hm : mask.length = records.length) :
    CanonicalCNFProgram.workBound (leafVariables width records mask) (leafCodes width records mask) ≤
      canonicalTimeBound width records.length := by
  refine (CanonicalCNFProgram.workBound_polynomial _ _).trans ?_
  unfold canonicalTimeBound
  gcongr
  exact clauseWire_length_le width records mask hm

theorem leafWord_length_le (width : ℕ) (records : List (List Bool)) (mask : List Bool)
    (hm : mask.length = records.length) :
    (leafWord width records mask).length ≤ satWordBound width records.length := by
  have h := input_runsIn_dataBits CanonicalCNFProgram.program
    (CanonicalCNFProgram.serialize_runsIn (leafVariables width records mask) (leafCodes width records mask))
  rw [terminal_dataBits] at h
  have hin := clauseWire_length_le width records mask hm
  have ht := canonicalTime_le width records mask hm
  change (leafWord width records mask).length ≤ _ at h
  unfold satWordBound
  omega

theorem batchWords_word_length (width : ℕ) (records containers : List (List Bool))
    (hc : ∀ bits ∈ containers, bits.length = records.length)
    (word : List Bool) (hword : word ∈ batchWords width records containers) :
    word.length ≤ satWordBound width records.length := by
  unfold batchWords at hword
  obtain ⟨bits,hbits,rfl⟩ := List.mem_map.mp hword
  have hm : bits.reverse.length = records.length := by
    simpa using hc bits (by simpa using hbits)
  exact leafWord_length_le width records bits.reverse hm

theorem batchWire_length_le (width : ℕ) (records containers : List (List Bool))
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    (batchWire width records containers).length ≤
      containers.length * (2 * satWordBound width records.length + 1) := by
  have bound : ∀ (words : List (List Bool)),
      (∀ word ∈ words, word.length ≤ satWordBound width records.length) →
      (words.flatMap FramedWordParser.wire).length ≤
        words.length * (2 * satWordBound width records.length + 1) := by
    intro words
    induction words with
    | nil => simp
    | cons word words ih =>
      intro h
      have hw := h word (by simp)
      have ht := ih (fun word hw => h word (by simp [hw]))
      simp only [List.flatMap_cons,List.length_append,FramedWordParser.wire_length,
        List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  simpa [batchWire] using bound (batchWords width records containers)
    (batchWords_word_length width records containers hc)

private theorem lifted_eval {r s l : ℕ} (p : Program r s l)
    (reg : Fin r → Fin 18) (stk : Fin s → Fin 64)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (a b : State r s) (d e : Data) {t : ℕ}
    (h : Trace p t (a.withPC (some p.entry)) (b.withPC none))
    (hri : ∀ i, d.regs (reg i) = a.regs i)
    (hsi : ∀ i, d.stacks (stk i) = a.stacks i)
    (hro : ∀ i, e.regs (reg i) = b.regs i)
    (hso : ∀ i, e.stacks (stk i) = b.stacks i)
    (hfr : ∀ i, (¬ ∃ j, reg j = i) → e.regs i = d.regs i)
    (hfs : ∀ i, (¬ ∃ j, stk j = i) → e.stacks i = d.stacks i) :
    Eval (.call (ProgramLinking.liftProgram p reg stk)) t d e := by
  have he := eval_call_lifted p reg stk d hr hs h
  have ha : embedState reg stk d a = d :=
    embedState_eq reg stk hr hs d d a hri hsi (fun _ _ => rfl) (fun _ _ => rfl)
  have hb : embedState reg stk d b = e :=
    embedState_eq reg stk hr hs d e b hro hso hfr hfs
  simpa only [ha, hb] using he

theorem prepare_eval (v p f : Bool) (source mask family batch : List Bool) (width : ℕ) :
    Eval (.seq copyFamily copyWidth) (7 * family.length + 7 * width + 10)
      (data v p f source mask family (CompactIncidenceProgram.unary width) batch)
      (wordState (wordState
        (data v p f source mask family (CompactIncidenceProgram.unary width) batch) 9 family)
        11 (CompactIncidenceProgram.unary width)) := by
  let a := data v p f source mask family (CompactIncidenceProgram.unary width) batch
  let b := wordState a 9 family
  let c := wordState b 11 (CompactIncidenceProgram.unary width)
  have h₁ : Eval copyFamily (7 * family.length + 5) a b := by
    have h := copy_eval a 42 9 45 0 1 (by decide) (by decide) (by decide) (by decide) rfl
    have he : afterCopy a 42 9 0 1 = b := by
      apply state_ext
      · funext i; fin_cases i <;> simp [a,b,wordState,data,afterCopy,readRegs]
      · funext i; simp [a,b,wordState,data,afterCopy,StackRoutines.copyStacks]
    rw [he] at h
    simpa [a,data] using h
  have h₂ : Eval copyWidth (7 * width + 5) b c := by
    have h := copy_eval b 43 11 45 0 1 (by decide) (by decide) (by decide) (by decide) rfl
    have he : afterCopy b 43 11 0 1 = c := by
      apply state_ext
      · funext i; fin_cases i <;> simp [a,b,c,wordState,data,afterCopy,readRegs]
      · funext i; simp [a,b,c,wordState,data,afterCopy,StackRoutines.copyStacks]
    rw [he] at h
    simpa [a,b,wordState,data,CompactColumnProgram.unary] using h
  convert h₁.seq h₂ using 1 <;> omega

theorem compactCall_eval (width : ℕ) (records : List (List Bool))
    (v p f : Bool) (source mask batch : List Bool)
    (hw : ∀ row ∈ records, row.length = width) (hm : mask.length = records.length) :
    ∃ t, t ≤ CompactIncidenceProgram.instructionBound width records.length + 1 ∧
      Eval compactCall t
        (wordState (wordState (data v p f source mask (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) batch) 9 (Encoding.encodeList id records))
          11 (CompactIncidenceProgram.unary width))
        (wordState (data v p f source [] (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) batch) 13
          (CompactIncidenceProgram.wire width records mask)) := by
  obtain ⟨t, ht, he⟩ := CompactIncidenceProgram.program_runsIn width records mask hw hm
  refine ⟨t, ht, ?_⟩
  apply lifted_eval CompactIncidenceProgram.program compactRegs compactStacks
    compactRegs_injective compactStacks_injective _ _ _ _ he
  · intro i; fin_cases i <;>
      simp [compactRegs,wordState,data,CompactIncidenceProgram.boundary,CompactIncidenceProgram.data]
  · intro i; fin_cases i <;>
      simp [compactStacks,wordState,data,CompactIncidenceProgram.boundary,
        CompactIncidenceProgram.data,CompactColumnProgram.unary]
  · intro i; fin_cases i <;> simp [compactRegs,wordState,data,StructuredProgram.ioState]
  · intro i; fin_cases i <;> simp [compactStacks,wordState,data,StructuredProgram.ioState]
  · intro i hi; rfl
  · intro i hi
    have h9 : i ≠ 9 := fun h => hi ⟨9, by simpa [compactStacks] using h.symm⟩
    have h11 : i ≠ 11 := fun h => hi ⟨11, by simpa [compactStacks] using h.symm⟩
    have h13 : i ≠ 13 := fun h => hi ⟨13, by simpa [compactStacks] using h.symm⟩
    have h41 : i ≠ 41 := fun h => hi ⟨10, by simpa [compactStacks] using h.symm⟩
    simp [wordState,data,h9,h11,h13,h41]

theorem rowCall_eval (width : ℕ) (records : List (List Bool))
    (v p f : Bool) (source mask batch : List Bool) :
    Eval rowCall (RowClauseProgram.instructionCost (mask.count true) (leafRows width records mask) + 1)
      (wordState (data v p f source [] (Encoding.encodeList id records)
        (CompactIncidenceProgram.unary width) batch) 13
        (CompactIncidenceProgram.wire width records mask))
      (wordState (data v p f source [] (Encoding.encodeList id records)
        (CompactIncidenceProgram.unary width) batch) 15
        (rawCNF (leafVariables width records mask) (leafCodes width records mask))) := by
  have he := RowClauseProgram.trace (mask.count true) (leafRows width records mask)
  change Trace RowClauseProgram.program _
    ((StructuredProgram.ioState 0 (rawCNF (mask.count true) (leafRows width records mask))).withPC
      (some RowClauseProgram.program.entry))
    ((StructuredProgram.ioState 1
      (rawCNF (leafVariables width records mask) (leafCodes width records mask))).withPC none) at he
  apply lifted_eval RowClauseProgram.program rowRegs rowStacks rowRegs_injective rowStacks_injective
    _ _ _ _ he
  · intro i; fin_cases i <;> simp [rowRegs,wordState,data,StructuredProgram.ioState]
  · intro i; fin_cases i <;> simp [rowStacks,wordState,data,StructuredProgram.ioState,
      CompactIncidenceProgram.wire,rawCNF,leafRows]
  · intro i; fin_cases i <;> simp [rowRegs,wordState,data,StructuredProgram.ioState]
  · intro i; fin_cases i <;> simp [rowStacks,wordState,data,StructuredProgram.ioState]
  · intro i hi; rfl
  · intro i hi
    have h13 : i ≠ 13 := fun h => hi ⟨0, by simpa [rowStacks] using h.symm⟩
    have h15 : i ≠ 15 := fun h => hi ⟨1, by simpa [rowStacks] using h.symm⟩
    simp [wordState,h13,h15]

theorem canonicalCall_eval (width : ℕ) (records : List (List Bool))
    (v p f : Bool) (source mask batch : List Bool) :
    ∃ t, t ≤ CanonicalCNFProgram.workBound (leafVariables width records mask)
        (leafCodes width records mask) ∧
      Eval canonicalCall t
        (wordState (data v p f source [] (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) batch) 15
          (rawCNF (leafVariables width records mask) (leafCodes width records mask)))
        (wordState (data v p f source [] (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) batch) 0 (leafWord width records mask)) := by
  obtain ⟨t, ht, he⟩ := CanonicalCNFProgram.serialize_runsIn
    (leafVariables width records mask) (leafCodes width records mask)
  change Trace CanonicalCNFProgram.program t
    ((StructuredProgram.ioState 15
      (rawCNF (leafVariables width records mask) (leafCodes width records mask))).withPC
      (some CanonicalCNFProgram.program.entry))
    ((StructuredProgram.ioState 0 (leafWord width records mask)).withPC none) at he
  refine ⟨t, ht, ?_⟩
  apply lifted_eval CanonicalCNFProgram.program canonicalRegs canonicalStacks
    canonicalRegs_injective canonicalStacks_injective _ _ _ _ he
  · intro i; fin_cases i <;> simp [canonicalRegs,wordState,data,StructuredProgram.ioState]
  · intro i; fin_cases i <;> simp [canonicalStacks,wordState,data,StructuredProgram.ioState]
  · intro i; fin_cases i <;> simp [canonicalRegs,wordState,data,StructuredProgram.ioState]
  · intro i; fin_cases i <;> simp [canonicalStacks,wordState,data,StructuredProgram.ioState]
  · intro i hi; rfl
  · intro i hi
    have h0 : i ≠ 0 := fun h => hi ⟨0, by simpa [canonicalStacks] using h.symm⟩
    have h15 : i ≠ 15 := fun h => hi ⟨15, by simpa [canonicalStacks] using h.symm⟩
    simp [wordState,h0,h15]

theorem emitCall_eval (v p f : Bool) (source family width batch word : List Bool) :
    Eval emitCall (7 * word.length + 6)
      (wordState (data v p f source [] family width batch) 0 word)
      (data v p f source [] family width (FramedWordParser.wire word ++ batch)) := by
  let a := wordState (data v p f source [] family width batch) 0 word
  have h := FramedWordEmitter.call_eval (0 : Fin 64) 1 44 (0 : Fin 18) 1
    (by decide) (by decide) (by decide) (by decide) word a.regs a.stacks
    (by simp [a,wordState]) (by simp [a,wordState,data])
  convert h using 1
  apply state_ext
  · funext i; fin_cases i <;> simp [a,wordState,data,readRegs]
  · funext i
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h44 : i = 44 <;>
      simp [FramedWordEmitter.emittedStacks,a,wordState,data,h0,h1,h44]

/-- Concrete leaf execution. The only hypotheses describe its input records;
no callback, backend execution, sorting or serialization assumption remains. -/
theorem leaf_eval (width : ℕ) (records : List (List Bool))
    (v p f : Bool) (source mask batch : List Bool)
    (hw : ∀ row ∈ records, row.length = width) (hm : mask.length = records.length) :
    ∃ t, t ≤ leafBudget width records.length ∧
      Eval leaf t
        (data v p f source mask (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) batch)
        (data v p f source [] (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width)
          (FramedWordParser.wire (leafWord width records mask) ++ batch)) := by
  have hprep := prepare_eval v p f source mask (Encoding.encodeList id records) batch width
  obtain ⟨a, ha, hc⟩ := compactCall_eval width records v p f source mask batch hw hm
  have hr := rowCall_eval width records v p f source mask batch
  obtain ⟨b, hb, hk⟩ := canonicalCall_eval width records v p f source mask batch
  have he := emitCall_eval v p f source (Encoding.encodeList id records)
    (CompactIncidenceProgram.unary width) batch (leafWord width records mask)
  generalize hcost : 7 * (Encoding.encodeList id records).length + 7 * width + 10 = tprep at hprep
  cases hprep with
  | @seq _ _ t₁ t₂ _ mid _ hp₁ hp₂ =>
    have ht := rowTime_le width records mask hm
    have hkbound := canonicalTime_le width records mask hm
    have hout := leafWord_length_le width records mask hm
    have hwire := CompactIncidenceProgram.family_length width records hw
    refine ⟨_, ?_, hp₁.seq (hp₂.seq (hc.seq (hr.seq (hk.seq he))))⟩
    unfold leafBudget
    rw [hwire] at hcost
    omega

theorem recordState_data (v p f v' p' f' : Bool)
    (source payload family width batch source' payload' : List Bool) :
    RecordPrograms.state ports (data v p f source payload family width batch)
      v' p' f' source' payload' = data v' p' f' source' payload' family width batch := by
  apply state_ext <;> funext i <;> fin_cases i <;> simp [RecordPrograms.state,ports,data]

/-- The greedy stream stores `mask.reverse`. Its actual frame parser restores
the forward availability bits needed by the compact-variable producer. -/
theorem reader_forward (mask tail family width batch : List Bool) :
    Eval (RecordPrograms.reader ports) (6 * mask.length + 4)
      (data true true false (Encoding.frame mask.reverse ++ tail) [] family width batch)
      (data false true false tail mask family width batch) := by
  simpa only [recordState_data] using ContainerMaskInput.reader_eval ports
    (data false false false [] [] family width batch) mask tail true true false

def invariant (width : ℕ) (records : List (List Bool)) (d : Data) : Prop :=
  ∃ v p f source payload batch, d = data v p f source payload
    (Encoding.encodeList id records) (CompactIncidenceProgram.unary width) batch

def effect (width : ℕ) (records : List (List Bool)) (bits : List Bool) (a b : Data) : Prop :=
  b.stacks 44 = FramedWordParser.wire (leafWord width records bits.reverse) ++ a.stacks 44

private theorem callback_contract (width : ℕ) (records : List (List Bool))
    (hw : ∀ row ∈ records, row.length = width) :
    RecordPrograms.CallbackContractWithOn ports leaf (fun _ => false)
      (fun _ => leafBudget width records.length) (invariant width records)
      (effect width records) (fun bits => bits.length = records.length) := by
  rintro bits tail base hbits ⟨v,p,f,source,payload,batch,rfl⟩
  have hm : bits.reverse.length = records.length := by simpa using hbits
  obtain ⟨t,ht,he⟩ := leaf_eval width records false true false tail bits.reverse batch hw hm
  let next := data false true false tail [] (Encoding.encodeList id records)
    (CompactIncidenceProgram.unary width)
    (FramedWordParser.wire (leafWord width records bits.reverse) ++ batch)
  refine ⟨t,next,ht,⟨false,true,false,tail,[],_,rfl⟩,?_,?_⟩
  · simp [effect,next,data]
  · simpa only [next,recordState_data] using he

theorem fold_words (width : ℕ) (records containers : List (List Bool)) (batch : List Bool) :
    containers.foldl (fun acc bits => FramedWordParser.wire
        (leafWord width records bits.reverse) ++ acc) batch =
      batchWire width records containers ++ batch := by
  induction containers generalizing batch with
  | nil => simp [batchWire,batchWords]
  | cons bits containers ih =>
    simp [List.foldl_cons,ih,batchWire,batchWords,List.reverse_cons,
      List.flatMap_append,List.append_assoc]

private theorem unread_false (containers : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) containers suffix = suffix := by
  induction containers <;> simp_all [RecordPrograms.unread]

theorem scanBudget_eq (width : ℕ) (records containers : List (List Bool))
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    RecordPrograms.budget (fun _ => leafBudget width records.length) containers =
      containers.length * (6 * records.length + 7 + leafBudget width records.length) := by
  induction containers with
  | nil => simp [RecordPrograms.budget]
  | cons bits containers ih =>
    have hb := hc bits (by simp)
    have ht := ih (fun bits h => hc bits (by simp [h]))
    simp [RecordPrograms.budget,hb,ht,Nat.add_mul] <;> omega

/-- Actual record parsing and concrete leaf execution for every container.
The output order is reversed because each framed SAT word is prepended. -/
theorem scan_eval (width : ℕ) (records containers : List (List Bool))
    (suffix batch : List Bool) (hw : ∀ row ∈ records, row.length = width)
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    ∃ t, t ≤ 3 + containers.length *
        (6 * records.length + 7 + leafBudget width records.length) ∧
      Eval scan t
        (data false false false (Encoding.encodeList id containers ++ suffix) []
          (Encoding.encodeList id records) (CompactIncidenceProgram.unary width) batch)
        (data false true false suffix [] (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) (batchWire width records containers ++ batch)) := by
  let base := data false false false [] [] (Encoding.encodeList id records)
    (CompactIncidenceProgram.unary width) batch
  have hi : invariant width records base := ⟨false,false,false,[],[],batch,rfl⟩
  obtain ⟨t,next,ht,hn,hvis,he⟩ := RecordPrograms.iterate_run_with_on ports leaf
    (fun _ => false) (fun _ => leafBudget width records.length)
    (invariant width records) (effect width records)
    (fun bits => bits.length = records.length) (callback_contract width records hw)
    containers suffix base hc hi false false false
  have hout := RecordPrograms.Visits.fold_of_false hvis (by simp)
    (fun d => d.stacks 44)
    (fun acc bits => FramedWordParser.wire (leafWord width records bits.reverse) ++ acc)
    (fun _ _ _ h => h)
  rw [fold_words] at hout
  obtain ⟨v,p,f,source,payload,out,rfl⟩ := hn
  change out = batchWire width records containers ++ batch at hout
  subst out
  have hany : containers.any (fun _ => false) = false := by simp
  refine ⟨t,?_,?_⟩
  · simpa [scanBudget_eq width records containers hc] using ht
  · simpa [scan,base,recordState_data,unread_false,hany] using he

theorem resetFlags_eval (source family width batch : List Bool) :
    Eval resetFlags 3 (data false true false source [] family width batch)
      (data false false false source [] family width batch) := by
  have h := RegisterResetProgram.clear_eval ([15,16,17] : List (Fin 18))
    (data false true false source [] family width batch)
  convert h using 1
  apply state_ext
  · funext i; fin_cases i <;> simp [data,RegisterResetProgram.cleared]
  · rfl

def instructionBound (width candidates containers : ℕ) : ℕ :=
  containers * (6 * candidates + 7 + leafBudget width candidates) + 7

/-- Complete native batch preparation, with static inputs preserved and all
leaf workspace empty. No input-dependent compiler or abstract callback occurs. -/
theorem command_eval (width : ℕ) (records containers : List (List Bool))
    (batch : List Bool) (hw : ∀ row ∈ records, row.length = width)
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    ∃ t, t + 1 ≤ instructionBound width records.length containers.length ∧
      Eval command t
        (data false false false (Encoding.encodeList id containers) []
          (Encoding.encodeList id records) (CompactIncidenceProgram.unary width) batch)
        (data false false false [] [] (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) (batchWire width records containers ++ batch)) := by
  obtain ⟨t,ht,hs⟩ := scan_eval width records containers [] batch hw hc
  simp only [List.append_nil] at hs
  have he := resetFlags_eval [] (Encoding.encodeList id records)
    (CompactIncidenceProgram.unary width) (batchWire width records containers ++ batch)
  refine ⟨t + 3,?_,hs.seq he⟩
  unfold instructionBound
  omega

theorem program_runsIn (width : ℕ) (records containers : List (List Bool))
    (batch : List Bool) (hw : ∀ row ∈ records, row.length = width)
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    RunsIn program (instructionBound width records.length containers.length)
      ((data false false false (Encoding.encodeList id containers) []
        (Encoding.encodeList id records) (CompactIncidenceProgram.unary width) batch).withPC
          (some program.entry))
      ((data false false false [] [] (Encoding.encodeList id records)
        (CompactIncidenceProgram.unary width) (batchWire width records containers ++ batch)).withPC none) := by
  obtain ⟨t,ht,he⟩ := command_eval width records containers batch hw hc
  exact ⟨t + 1,ht,compiled_halt_trace he 40 44⟩

theorem primitive_runs (width : ℕ) (records containers : List (List Bool))
    (batch : List Bool) (hw : ∀ row ∈ records, row.length = width)
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    Computation.RunsIn (primitive program).step
      (primitiveOverhead program * instructionBound width records.length containers.length)
      (primitiveCfg program
        ((data false false false (Encoding.encodeList id containers) []
          (Encoding.encodeList id records) (CompactIncidenceProgram.unary width) batch).withPC
            (some program.entry)))
      (primitiveCfg program
        ((data false false false [] [] (Encoding.encodeList id records)
          (CompactIncidenceProgram.unary width) (batchWire width records containers ++ batch)).withPC none)) :=
  primitive_execution program (program_runsIn width records containers batch hw hc)

end Sudoku.ContainerCNFBatchProgram
