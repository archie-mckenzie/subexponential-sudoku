import Sudoku.GreedyControllerProgram
import Sudoku.GreedyDegreeProgram
import Sudoku.GreedyRoundProgram
import Sudoku.PreprocessingBits
import Sudoku.GreedyFallbackProgram
import Sudoku.GreedySmallSizeGuardProgram
import Sudoku.GreedyUniformFallbackProgram
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives
import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram
import Mathlib.Data.List.FinRange

/-!
# Scanning every small fingerprint

This module supplies a concrete strict-cardinality test and the fixed framed
record controller for the list of fingerprints. The latter is an integration
theorem: its callback must still supply the actual copying, initialization,
single-fingerprint execution, final union, serialization, and cleanup trace.
It does not replace that implementation by a semantic function instruction.
-/

namespace Sudoku.GreedyAllFingerprintsProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

namespace Retain

abbrev Data := State 4 3

def countRegs : Fin 2 → Fin 4 := ![0, 1]
def countStacks : Fin 2 → Fin 3 := ![0, 1]
def compareStacks : Fin 2 → Fin 3 := ![2, 1]

theorem countRegs_injective : Function.Injective countRegs := by decide
theorem countStacks_injective : Function.Injective countStacks := by decide
theorem compareStacks_injective : Function.Injective compareStacks := by decide

def data (regs : Fin 4 → Bool) (row degree ell : List Bool) : Data :=
  ⟨regs, ![row, degree, ell]⟩

abbrev count : Cmd 4 3 :=
  .call (ProgramLinking.liftProgram GreedyDegreeProgram.program countRegs countStacks)

abbrev compare : Cmd 4 3 :=
  .call (ProgramLinking.liftProgram Subexp.UnaryCompare.program id compareStacks)

def command : Cmd 4 3 :=
  .seq count (.seq compare (.base (.atom (.bnot 3 3))))

abbrev program := compiled command 0 0

theorem embed_count (frame : Data) (small : State 2 2) :
    embedState countRegs countStacks frame small =
      data ![small.regs 0, small.regs 1, frame.regs 2, frame.regs 3]
        (small.stacks 0) (small.stacks 1) (frame.stacks 2) := by
  apply state_ext
  · funext i
    fin_cases i
    · exact embedState_register countRegs countStacks frame small countRegs_injective 0
    · exact embedState_register countRegs countStacks frame small countRegs_injective 1
    · exact embedState_register_frame countRegs countStacks frame small 2 (by decide)
    · exact embedState_register_frame countRegs countStacks frame small 3 (by decide)
  · funext i
    fin_cases i
    · exact embedState_stack countRegs countStacks frame small countStacks_injective 0
    · exact embedState_stack countRegs countStacks frame small countStacks_injective 1
    · exact embedState_stack_frame countRegs countStacks frame small 2 (by decide)

theorem embed_compare (frame : Data) (small : State 4 2) :
    embedState id compareStacks frame small =
      data small.regs (frame.stacks 0) (small.stacks 1) (small.stacks 0) := by
  apply state_ext
  · funext i
    exact embedState_register id compareStacks frame small Function.injective_id i
  · funext i
    fin_cases i
    · exact embedState_stack_frame id compareStacks frame small 0 (by decide)
    · exact embedState_stack id compareStacks frame small compareStacks_injective 1
    · exact embedState_stack id compareStacks frame small compareStacks_injective 0

theorem count_eval (regs : Fin 4 → Bool) (row ell : List Bool) :
    Eval count (3 * row.length + row.count true + 3) (data regs row [] ell)
      (data ![false, false, regs 2, regs 3] []
        (List.replicate (row.count true) true) ell) := by
  let a : State 2 2 := ⟨![regs 0, regs 1], ![row, []]⟩
  let b : State 2 2 := ⟨![false, false], ![[], List.replicate (row.count true) true]⟩
  have hc := GreedyDegreeProgram.count_trace row [] (regs 0) (regs 1)
  have hh : Trace GreedyDegreeProgram.program 1
      (GreedyDegreeProgram.cfg 4 false false [] (List.replicate (row.count true) true ++ []))
      (b.withPC none) := by
    refine Computation.Trace.cons ?_ (.refl _)
    simp [step, GreedyDegreeProgram.cfg, GreedyDegreeProgram.program, execInstr, b,
      StructuredProgram.State.withPC]
  have ht : Trace GreedyDegreeProgram.program (3 * row.length + row.count true + 3)
      (a.withPC (some GreedyDegreeProgram.program.entry)) (b.withPC none) := by
    simpa [a, GreedyDegreeProgram.cfg, GreedyDegreeProgram.program,
      StructuredProgram.State.withPC, Nat.add_assoc] using hc.trans hh
  have he := eval_call_lifted GreedyDegreeProgram.program countRegs countStacks
    (data regs row [] ell) countRegs_injective countStacks_injective ht
  rw [embed_count, embed_count] at he
  have hr : (![regs 0, regs 1, regs 2, regs 3] : Fin 4 → Bool) = regs := by
    funext i
    fin_cases i <;> rfl
  simpa [a, b, data, hr] using he

/-- A concrete scratch-word predicate for `fingerprint.card < ell`.
The row is consumed, and both unary comparison residues are explicitly
bounded so a surrounding callback can charge their physical cleanup. -/
theorem command_eval (regs : Fin 4 → Bool) (row ell : List Bool) :
    ∃ n ≤ 8 * row.length + 10, ∃ b : Data,
      Eval command n (data regs row [] ell) b ∧
      b.regs 3 = decide (row.count true < ell.length) ∧
      b.stacks 0 = [] ∧ (b.stacks 1).length ≤ row.count true ∧
      (b.stacks 2).length ≤ ell.length := by
  let countedRegs : Fin 4 → Bool := ![false, false, regs 2, regs 3]
  let counted := data countedRegs [] (List.replicate (row.count true) true) ell
  obtain ⟨time, htime, c, hc, hpc, hout⟩ := Subexp.UnaryCompare.runs countedRegs
    ell (List.replicate (row.count true) true)
  let small : State 4 2 := ⟨c.regs, c.stacks⟩
  have hcfg : small.withPC none = c := by
    cases c
    simp_all [small, StructuredProgram.State.withPC]
  let start : State 4 2 :=
    ⟨countedRegs, Subexp.UnaryCompare.pairStacks ell (List.replicate (row.count true) true)⟩
  have ht : Trace Subexp.UnaryCompare.program time
      (start.withPC (some Subexp.UnaryCompare.program.entry)) (small.withPC none) := by
    rw [hcfg]
    exact hc
  have he := eval_call_lifted Subexp.UnaryCompare.program id compareStacks counted
    Function.injective_id compareStacks_injective ht
  rw [embed_compare, embed_compare] at he
  change Eval compare time counted (data c.regs [] (c.stacks 1) (c.stacks 0)) at he
  let result := (StructuredProgram.Atom.bnot (3 : Fin 4) (3 : Fin 4)).eval
    (data c.regs [] (c.stacks 1) (c.stacks 0))
  have htotal := (count_eval regs row ell).seq
    (he.seq (Eval.base (StructuredProgram.Eval.atom (.bnot 3 3)
      (data c.regs [] (c.stacks 1) (c.stacks 0)))))
  have hleft := Subexp.UnaryCompare.trace_length_le hc (0 : Fin 2)
  have hright := Subexp.UnaryCompare.trace_length_le hc (1 : Fin 2)
  simp [Subexp.UnaryCompare.start, Subexp.UnaryCompare.pairStacks] at hleft hright htime hout
  have hcount : row.count true ≤ row.length := List.count_le_length
  refine ⟨_, ?_, result, htotal, ?_, rfl, hright, hleft⟩
  · have hm : min ell.length (row.count true) ≤ row.count true := Nat.min_le_right _ _
    omega
  · simp only [result, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, data, Function.update_same, hout]
    by_cases h : ell.length ≤ row.count true
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]

theorem retain_trace (regs : Fin 4 → Bool) (row ell : List Bool) :
    ∃ n ≤ 8 * row.length + 11, ∃ b : Data,
      Trace program n ((data regs row [] ell).withPC (some program.entry)) (b.withPC none) ∧
      b.regs 3 = decide (row.count true < ell.length) ∧
      b.stacks 0 = [] ∧ (b.stacks 1).length ≤ row.count true ∧
      (b.stacks 2).length ≤ ell.length := by
  obtain ⟨n, hn, b, he, hb, h0, h1, h2⟩ := command_eval regs row ell
  exact ⟨n + 1, by omega, b, compiled_halt_trace he 0 0, hb, h0, h1, h2⟩

end Retain

theorem mask_count_true {width : ℕ} (s : Finset (Fin width)) :
    (PreprocessingBits.mask id s).count true = s.card := by
  have h := List.Nodup.card_eq_countP (P := fun i : Fin width => i ∈ s)
    (List.nodup_finRange width)
  have hfilter : (List.finRange width).toFinset.filter (fun i => i ∈ s) = s := by
    ext i
    simp
  rw [hfilter] at h
  simpa [PreprocessingBits.mask, List.ofFn_eq_map, List.count_eq_countP,
    List.countP_map, Function.comp_def] using h.symm

/-- On actual incidence masks, the paid bit test is exactly the strict
fingerprint-cardinality condition in `GreedyContainers.containers`. -/
theorem retain_mask_trace {width : ℕ} (regs : Fin 4 → Bool)
    (fingerprint : Finset (Fin width)) (ell : ℕ) :
    ∃ n ≤ 8 * width + 11, ∃ b : Retain.Data,
      Trace Retain.program n
        ((Retain.data regs (PreprocessingBits.mask id fingerprint) []
          (List.replicate ell false)).withPC (some Retain.program.entry))
        (b.withPC none) ∧ b.regs 3 = decide (fingerprint.card < ell) ∧
      b.stacks 0 = [] ∧ (b.stacks 1).length ≤ fingerprint.card ∧
      (b.stacks 2).length ≤ ell := by
  simpa only [PreprocessingBits.mask_length, mask_count_true, List.length_replicate] using
    Retain.retain_trace regs (PreprocessingBits.mask id fingerprint) (List.replicate ell false)

/-- These port maps are finite static program parameters. The caller fixes
them once when linking the concrete single-fingerprint driver; neither the
family length nor its masks change the maps or the instruction table. -/
structure Ports (r s : ℕ) where
  records : RecordPrograms.Ports r s
  threshold : Fin s
  temporary : Fin s
  output : Fin s
  testRegisters : Fin 4 → Fin r
  testStacks : Fin 3 → Fin s
  testRegisters_injective : Function.Injective testRegisters
  testStacks_injective : Function.Injective testStacks

abbrev copyFingerprint {r s : ℕ} (p : Ports r s) : Cmd r s :=
  .call (StackRoutines.copyProgram p.records.payload (p.testStacks 0) p.temporary
    (p.testRegisters 0) (p.testRegisters 1))

abbrev copyThreshold {r s : ℕ} (p : Ports r s) : Cmd r s :=
  .call (StackRoutines.copyProgram p.threshold (p.testStacks 2) p.temporary
    (p.testRegisters 0) (p.testRegisters 1))

abbrev retainCall {r s : ℕ} (p : Ports r s) : Cmd r s :=
  .call (ProgramLinking.liftProgram Retain.program p.testRegisters p.testStacks)

/-- Both comparison residues are erased by actual loops. The row work stack
was already consumed by the cardinality program. -/
abbrev clearTest {r s : ℕ} (p : Ports r s) : Cmd r s :=
  .seq (.call (StackRoutines.clearProgram (p.testStacks 1)
      (p.testRegisters 0) (p.testRegisters 1)))
    (.call (StackRoutines.clearProgram (p.testStacks 2)
      (p.testRegisters 0) (p.testRegisters 1)))

abbrev discard {r s : ℕ} (p : Ports r s) : Cmd r s :=
  .call (StackRoutines.clearProgram p.records.payload (p.testRegisters 0) (p.testRegisters 1))

abbrev restoreFlags {r s : ℕ} (p : Ports r s) : Cmd r s :=
  .seq (.base (.atom (.set p.records.tag false)))
    (.seq (.base (.atom (.set p.records.present true)))
      (.base (.atom (.set p.records.found false))))

/-- Concrete callback syntax. `selectedDriver` must be the linked program
that initializes empty accepted/rejected masks, executes the fingerprint,
forms its final container, serializes it, and clears its own workspace.
Unretained fingerprints are consumed by the explicit discard loop. -/
def callback {r s : ℕ} (p : Ports r s) (selectedDriver : Cmd r s) : Cmd r s :=
  .seq (copyFingerprint p) (.seq (copyThreshold p) (.seq (retainCall p)
    (.seq (clearTest p) (.seq (.ite (p.testRegisters 3) selectedDriver (discard p))
      (restoreFlags p)))))

abbrev command {r s : ℕ} (p : Ports r s) (selectedDriver : Cmd r s) : Cmd r s :=
  RecordPrograms.iterate p.records (callback p selectedDriver)

abbrev program {r s : ℕ} (p : Ports r s) (selectedDriver : Cmd r s) :=
  compiled (command p selectedDriver) p.records.source p.output

/-- Output rows may repeat; enumeration requires no duplicate-removal pass. -/
def outputRows {E : Type*} [LinearOrder E] (ground : Finset E)
    (family : Finset (Finset E)) (ell d : ℕ) (rows : List (Finset E)) : List (Finset E) :=
  (rows.filter (fun row => decide (row.card < ell))).map
    (GreedyContainers.container ground family ell d)

theorem outputRows_toFinset {E : Type*} [LinearOrder E] (ground : Finset E)
    (family : Finset (Finset E)) (ell d : ℕ) (rows : List (Finset E))
    (hrows : rows.toFinset = family) :
    (outputRows ground family ell d rows).toFinset =
      GreedyContainers.containers ground family ell d := by
  ext s
  simp only [outputRows, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq, GreedyContainers.containers, Finset.mem_image, Finset.mem_filter]
  simp only [← hrows, List.mem_toFinset]

theorem outputRows_length_le {E : Type*} [LinearOrder E] (ground : Finset E)
    (family : Finset (Finset E)) (ell d : ℕ) (rows : List (Finset E)) :
    (outputRows ground family ell d rows).length ≤ rows.length := by
  simpa [outputRows] using List.length_filter_le (fun row : Finset E => decide (row.card < ell)) rows

def emitWord (keep : List Bool → Bool) (container : List Bool → List Bool)
    (row output : List Bool) : List Bool :=
  if keep row then true :: (Encoding.frame (container row) ++ output) else output

def emitted (keep : List Bool → Bool) (container : List Bool → List Bool) :
    List (List Bool) → List Bool → List Bool
  | [], output => output
  | row :: rest, output => emitted keep container rest (emitWord keep container row output)

theorem emitted_eq_fold (keep : List Bool → Bool) (container : List Bool → List Bool)
    (rows : List (List Bool)) (output : List Bool) :
    emitted keep container rows output =
      rows.foldl (fun output row => emitWord keep container row output) output := by
  induction rows generalizing output with
  | nil => rfl
  | cons row rows ih => simp only [emitted, List.foldl_cons, ih]

def outputEffect {r s : ℕ} (output : Fin s) (keep : List Bool → Bool)
    (container : List Bool → List Bool) (row : List Bool) (a b : State r s) : Prop :=
  b.stacks output = emitWord keep container row (a.stacks output)

theorem visits_output {r s : ℕ} (output : Fin s) (keep : List Bool → Bool)
    (container : List Bool → List Bool) (rows : List (List Bool)) (a b : State r s)
    (h : RecordPrograms.Visits (fun _ => false) (outputEffect output keep container) rows a b) :
    b.stacks output = emitted keep container rows (a.stacks output) := by
  rw [emitted_eq_fold]
  exact h.fold_of_false (by simp) (fun state => state.stacks output)
    (fun output row => emitWord keep container row output) (fun _ _ _ he => he)

theorem budget_le (cost width : ℕ) (rows : List (List Bool))
    (hw : ∀ row ∈ rows, row.length ≤ width) :
    RecordPrograms.budget (fun _ => cost) rows ≤ rows.length * (6 * width + cost + 7) := by
  induction rows with
  | nil => simp [RecordPrograms.budget]
  | cons row rows ih =>
    have hrow := hw row (by simp)
    have hrest := ih (fun row hr => hw row (by simp [hr]))
    simp only [RecordPrograms.budget, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The actual fixed framed-record loop. Its callback contract is deliberately
explicit: it must count/test the fingerprint, initialize empty accepted and
rejected masks, run the measured single-fingerprint controller, compute the
final union, emit its record, and erase its scratch words. -/
theorem all_fingerprints_trace {r s : ℕ} (p : RecordPrograms.Ports r s)
    (callback : Cmd r s) (output : Fin s) (keep : List Bool → Bool)
    (container : List Bool → List Bool) (invariant : State r s → Prop)
    (width cost : ℕ)
    (contract : RecordPrograms.CallbackContractWithOn p callback (fun _ => false)
      (fun _ => cost) invariant (outputEffect output keep container) (fun row => row.length ≤ width))
    (rows : List (List Bool)) (suffix : List Bool) (a : State r s)
    (hw : ∀ row ∈ rows, row.length ≤ width) (ha : invariant a) :
    ∃ n ≤ 4 + rows.length * (6 * width + cost + 7), ∃ b,
      invariant b ∧ b.stacks output = emitted keep container rows (a.stacks output) ∧
      Trace (compiled (RecordPrograms.iterate p callback) p.source output) n
        ((RecordPrograms.state p a false false false
          (Encoding.encodeList id rows ++ suffix) []).withPC
            (some (compiled (RecordPrograms.iterate p callback) p.source output).entry))
        ((RecordPrograms.state p b false true false suffix []).withPC none) := by
  obtain ⟨n, b, hn, hb, hv, he⟩ := RecordPrograms.iterate_run_with_on p callback
    (fun _ => false) (fun _ => cost) invariant (outputEffect output keep container)
    (fun row => row.length ≤ width) contract rows suffix a hw ha false false false
  have hunread : RecordPrograms.unread (fun _ => false) rows suffix = suffix := by
    induction rows with
    | nil => rfl
    | cons row rows ih => simpa [RecordPrograms.unread] using ih
  have hany : rows.any (fun _ => false) = false := by simp
  rw [hunread, hany] at he
  refine ⟨n + 1, ?_, b, hb, visits_output output keep container rows a b hv,
    compiled_halt_trace he p.source output⟩
  have hbudget := budget_le cost width rows hw
  omega

namespace Native

abbrev Data := GreedyRoundProgram.Data
abbrev Code := GreedyRoundProgram.Code

namespace Port
abbrev nBinary : Fin 64 := 44
abbrev fourEllBinary : Fin 64 := 45
abbrev ell : Fin 64 := 46
abbrev output : Fin 64 := 47
abbrev source : Fin 64 := 61
abbrev width : Fin 64 := 63
end Port

/-- The all-fingerprint controller shares the fixed 20-register, 64-stack
round layout. Its persistent stream, output, ell, and width ports are outside
every scratch region of the round. -/
def ports : Ports 20 64 where
  records := {
    tag := 16
    present := 17
    found := 15
    source := Port.source
    payload := GreedyRoundProgram.Port.target
    tag_ne_present := by decide
    found_ne_tag := by decide
    found_ne_present := by decide
    source_ne_payload := by decide }
  threshold := Port.ell
  temporary := GreedyRoundProgram.Port.copyScratch
  output := Port.output
  testRegisters := GreedyRoundProgram.registers (by decide)
  testStacks := ![0, 1, 2]
  testRegisters_injective := GreedyRoundProgram.registers_injective (by decide)
  testStacks_injective := by decide

def inputScratch : List (Fin 64) := GreedyRoundProgram.workStacks ++
  GreedyRoundProgram.roundBuffers ++ [GreedyRoundProgram.Port.accepted,
    GreedyRoundProgram.Port.rejected, GreedyRoundProgram.Port.fuel]

abbrev resetInputs : Code := CallWorkspace.reset 0 1 inputScratch GreedyRoundProgram.workRegisters

/-- The false-unary width master is itself an empty incidence mask. Two
measured copies initialize the accepted and rejected masks. -/
abbrev initializeMasks : Code := .seq resetInputs
  (.seq (GreedyRoundProgram.copy Port.width GreedyRoundProgram.Port.accepted)
    (GreedyRoundProgram.copy Port.width GreedyRoundProgram.Port.rejected))

def resetState (a : Data) : Data :=
  CallWorkspace.resetState 0 1 inputScratch GreedyRoundProgram.workRegisters a

def initializedMasks (a : Data) : Data :=
  afterCopy (afterCopy (resetState a) Port.width GreedyRoundProgram.Port.accepted 0 1)
    Port.width GreedyRoundProgram.Port.rejected 0 1

/-- Initialization pays for old masks and counters before allocating their
new contents. In particular, repeated fingerprint queries do not obtain empty
accepted/rejected masks by replacing the initial state mathematically. -/
theorem initializeMasks_eval (a : Data) (htmp : a.stacks GreedyRoundProgram.Port.copyScratch = []) :
    Eval initializeMasks
      (CallWorkspace.clearTime 0 1 inputScratch a + GreedyRoundProgram.workRegisters.length +
        14 * (a.stacks Port.width).length + 10) a (initializedMasks a) := by
  let a₀ := resetState a
  let a₁ := afterCopy a₀ Port.width GreedyRoundProgram.Port.accepted 0 1
  have hreset := CallWorkspace.reset_eval 0 1 inputScratch GreedyRoundProgram.workRegisters a
  have ht₀ : a₀.stacks GreedyRoundProgram.Port.copyScratch = [] := by
    rw [show a₀ = resetState a from rfl, resetState, CallWorkspace.reset_stack]
    rw [if_neg (by decide)]
    exact htmp
  have hw₀ : a₀.stacks Port.width = a.stacks Port.width := by
    rw [show a₀ = resetState a from rfl, resetState, CallWorkspace.reset_stack]
    rfl
  have ht₁ : a₁.stacks GreedyRoundProgram.Port.copyScratch = [] := by
    simpa [a₁, afterCopy, StackRoutines.copyStacks, GreedyRoundProgram.Port.copyScratch,
      GreedyRoundProgram.Port.accepted] using ht₀
  have hw₁ : a₁.stacks Port.width = a.stacks Port.width := by
    simpa [a₁, afterCopy, StackRoutines.copyStacks, Port.width,
      GreedyRoundProgram.Port.accepted] using hw₀
  have h₁ := GreedyRoundProgram.copy_eval Port.width GreedyRoundProgram.Port.accepted a₀
    (by decide) (by decide) (by decide) ht₀
  have h₂ := GreedyRoundProgram.copy_eval Port.width GreedyRoundProgram.Port.rejected a₁
    (by decide) (by decide) (by decide) ht₁
  have h := hreset.seq (h₁.seq h₂)
  simp only [hw₀, hw₁] at h
  have hcost : (CallWorkspace.clearTime 0 1 inputScratch a + GreedyRoundProgram.workRegisters.length) +
      ((7 * (a.stacks Port.width).length + 5) + (7 * (a.stacks Port.width).length + 5)) =
      CallWorkspace.clearTime 0 1 inputScratch a + GreedyRoundProgram.workRegisters.length +
        14 * (a.stacks Port.width).length + 10 := by omega
  rw [hcost] at h
  exact h

theorem initialized_masks (a : Data) :
    (initializedMasks a).stacks GreedyRoundProgram.Port.accepted = a.stacks Port.width ∧
    (initializedMasks a).stacks GreedyRoundProgram.Port.rejected = a.stacks Port.width ∧
    (initializedMasks a).stacks GreedyRoundProgram.Port.fuel = [] := by
  have hw : Port.width ∉ inputScratch := by decide
  have ha : GreedyRoundProgram.Port.accepted ∈ inputScratch := by decide
  have hr : GreedyRoundProgram.Port.rejected ∈ inputScratch := by decide
  have hf : GreedyRoundProgram.Port.fuel ∈ inputScratch := by decide
  simp [initializedMasks, afterCopy, StackRoutines.copyStacks, resetState,
    CallWorkspace.reset_stack, hw, ha, hr, hf, Port.width,
    GreedyRoundProgram.Port.accepted, GreedyRoundProgram.Port.rejected, GreedyRoundProgram.Port.fuel]

theorem initializedMasks_frame (a : Data) (j : Fin 64)
    (ha : j ≠ GreedyRoundProgram.Port.accepted) (hr : j ≠ GreedyRoundProgram.Port.rejected) :
    (initializedMasks a).stacks j = if j ∈ inputScratch then [] else a.stacks j := by
  simp [initializedMasks, afterCopy, StackRoutines.copyStacks, resetState,
    CallWorkspace.reset_stack, ha, hr]

def fuelStacks : Fin 2 → Fin 64 := ![0, GreedyRoundProgram.Port.fuel]

theorem fuelStacks_injective : Function.Injective fuelStacks := by decide

abbrev fuelCall : Code := .call (ProgramLinking.liftProgram GreedyDegreeProgram.program
  (GreedyRoundProgram.registers (by decide)) fuelStacks)

/-- The ground mask, rather than the ambient width, determines the exact
fuel length. This also handles uniformly the smaller ground sets arising in
solution-recovery queries. The ground master itself is preserved. -/
abbrev initializeCommand : Code := .seq initializeMasks
  (.seq (GreedyRoundProgram.copy GreedyRoundProgram.Port.ground 0)
    (.seq fuelCall GreedyRoundProgram.clearWork))

def afterFuel (a : Data) : Data :=
  ⟨readRegs a.regs 0 1 none,
    Function.update (Function.update a.stacks 0 []) GreedyRoundProgram.Port.fuel
      (List.replicate ((a.stacks 0).count true) true)⟩

theorem afterFuel_length {width : ℕ} (ground : Finset (Fin width)) (a : Data)
    (hground : a.stacks 0 = PreprocessingBits.mask id ground) :
    ((afterFuel a).stacks GreedyRoundProgram.Port.fuel).length = ground.card := by
  simp [afterFuel, hground, mask_count_true]

/-- Exact lifted execution of the fuel-popcount call on its actual scratch
configuration. Both entry registers and the empty output word are explicit. -/
theorem fuel_eval (a : Data) (h0 : a.regs 0 = false) (h1 : a.regs 1 = false)
    (hf : a.stacks GreedyRoundProgram.Port.fuel = []) :
    Eval fuelCall (3 * (a.stacks 0).length + (a.stacks 0).count true + 3) a (afterFuel a) := by
  let reg : Fin 2 → Fin 20 := GreedyRoundProgram.registers (by decide)
  let small : State 2 2 := ⟨![false, false], ![a.stacks 0, []]⟩
  let result : State 2 2 :=
    ⟨![false, false], ![[], List.replicate ((a.stacks 0).count true) true]⟩
  have ht : Trace GreedyDegreeProgram.program
      (3 * (a.stacks 0).length + (a.stacks 0).count true + 3)
      (small.withPC (some GreedyDegreeProgram.program.entry)) (result.withPC none) := by
    have hh := GreedyDegreeProgram.halt_trace (a.stacks 0)
    rw [GreedyDegreeProgram.initial_eq] at hh
    simpa [small, result, GreedyDegreeProgram.cfg, GreedyDegreeProgram.final,
      GreedyDegreeProgram.program, StructuredProgram.State.withPC] using hh
  have he := eval_call_lifted GreedyDegreeProgram.program reg fuelStacks a
    (GreedyRoundProgram.registers_injective (by decide)) fuelStacks_injective ht
  have hstart : embedState reg fuelStacks a small = a := by
    apply embedState_eq reg fuelStacks (GreedyRoundProgram.registers_injective (by decide))
      fuelStacks_injective a a small
    · intro i
      fin_cases i
      · simpa [reg, GreedyRoundProgram.registers, small] using h0
      · simpa [reg, GreedyRoundProgram.registers, small] using h1
    · intro i
      fin_cases i
      · rfl
      · exact hf
    · intros; rfl
    · intros; rfl
  have hfinish : embedState reg fuelStacks a result = afterFuel a := by
    apply embedState_eq reg fuelStacks (GreedyRoundProgram.registers_injective (by decide))
      fuelStacks_injective a (afterFuel a) result
    · intro i
      fin_cases i <;> simp [reg, GreedyRoundProgram.registers, result, afterFuel, readRegs]
    · intro i
      fin_cases i <;> simp [fuelStacks, result, afterFuel, GreedyRoundProgram.Port.fuel]
    · intro j hj
      have hzero : j ≠ 0 := by
        intro h
        apply hj
        exact ⟨0, h.symm⟩
      have hone : j ≠ 1 := by
        intro h
        apply hj
        exact ⟨1, h.symm⟩
      simp [afterFuel, readRegs, hzero, hone]
    · intro j hj
      have hzero : j ≠ 0 := by
        intro h
        apply hj
        exact ⟨0, h.symm⟩
      have hfuel : j ≠ GreedyRoundProgram.Port.fuel := by
        intro h
        apply hj
        exact ⟨1, h.symm⟩
      simp [afterFuel, hzero, hfuel]
  rwa [hstart, hfinish] at he

def preparedGround (a : Data) : Data :=
  afterCopy (initializedMasks a) GreedyRoundProgram.Port.ground 0 0 1

theorem preparedGround_word (a : Data) :
    (preparedGround a).stacks 0 = a.stacks GreedyRoundProgram.Port.ground := by
  have hg := initializedMasks_frame a GreedyRoundProgram.Port.ground (by decide) (by decide)
  have hz := initializedMasks_frame a 0 (by decide) (by decide)
  rw [if_neg (by decide)] at hg
  rw [if_pos (by decide)] at hz
  simp [preparedGround, afterCopy, StackRoutines.copyStacks, hg, hz]

def initialized (a : Data) : Data :=
  CallWorkspace.resetState 0 1 GreedyRoundProgram.workStacks GreedyRoundProgram.workRegisters
    (afterFuel (preparedGround a))

theorem initialized_masks_and_fuel (a : Data) :
    (initialized a).stacks GreedyRoundProgram.Port.accepted = a.stacks Port.width ∧
    (initialized a).stacks GreedyRoundProgram.Port.rejected = a.stacks Port.width ∧
    ((initialized a).stacks GreedyRoundProgram.Port.fuel).length =
      (a.stacks GreedyRoundProgram.Port.ground).count true := by
  have hm := initialized_masks a
  have ha : GreedyRoundProgram.Port.accepted ∉ GreedyRoundProgram.workStacks := by decide
  have hr : GreedyRoundProgram.Port.rejected ∉ GreedyRoundProgram.workStacks := by decide
  refine ⟨?_, ?_, ?_⟩
  · simpa [initialized, CallWorkspace.reset_stack, ha,
      afterFuel, preparedGround, afterCopy, StackRoutines.copyStacks,
      GreedyRoundProgram.Port.accepted, GreedyRoundProgram.Port.fuel] using hm.1
  · simpa [initialized, CallWorkspace.reset_stack, hr,
      afterFuel, preparedGround, afterCopy, StackRoutines.copyStacks,
      GreedyRoundProgram.Port.rejected, GreedyRoundProgram.Port.fuel] using hm.2.1
  · rw [initialized, CallWorkspace.reset_stack, if_neg (by decide)]
    simp [afterFuel, preparedGround_word]

theorem initialized_fuel_card {width : ℕ} (ground : Finset (Fin width)) (a : Data)
    (hg : a.stacks GreedyRoundProgram.Port.ground = PreprocessingBits.mask id ground) :
    ((initialized a).stacks GreedyRoundProgram.Port.fuel).length = ground.card := by
  rw [(initialized_masks_and_fuel a).2.2, hg, mask_count_true]

/-- This exact time expression is derived from the traces of erasure,
copying, ground popcount, and cleanup. It is not an assigned semantic cost. -/
def initializeTime (a : Data) : ℕ :=
  (CallWorkspace.clearTime 0 1 inputScratch a + GreedyRoundProgram.workRegisters.length +
    14 * (a.stacks Port.width).length + 10) +
  ((7 * ((initializedMasks a).stacks GreedyRoundProgram.Port.ground).length + 5) +
  ((3 * ((preparedGround a).stacks 0).length + ((preparedGround a).stacks 0).count true + 3) +
  (CallWorkspace.clearTime 0 1 GreedyRoundProgram.workStacks (afterFuel (preparedGround a)) +
    GreedyRoundProgram.workRegisters.length)))

theorem initialize_eval (a : Data) (htmp : a.stacks GreedyRoundProgram.Port.copyScratch = []) :
    Eval initializeCommand (initializeTime a) a (initialized a) := by
  have ht : (initializedMasks a).stacks GreedyRoundProgram.Port.copyScratch = [] := by
    rw [initializedMasks_frame a _ (by decide) (by decide), if_neg (by decide)]
    exact htmp
  have hf : (preparedGround a).stacks GreedyRoundProgram.Port.fuel = [] := by
    simpa [preparedGround, afterCopy, StackRoutines.copyStacks,
      GreedyRoundProgram.Port.fuel] using (initialized_masks a).2.2
  have h0 : (preparedGround a).regs 0 = false := by simp [preparedGround, afterCopy, readRegs]
  have h1 : (preparedGround a).regs 1 = false := by simp [preparedGround, afterCopy, readRegs]
  have hinit := initializeMasks_eval a htmp
  have hcopy := GreedyRoundProgram.copy_eval GreedyRoundProgram.Port.ground 0 (initializedMasks a)
    (by decide) (by decide) (by decide) ht
  have hfuel := fuel_eval (preparedGround a) h0 h1 hf
  have hclear := GreedyRoundProgram.clearWork_eval (afterFuel (preparedGround a))
  exact hinit.seq (hcopy.seq (hfuel.seq hclear))

def unionStacks : Fin 3 → Fin 64 := ![0, GreedyRoundProgram.Port.active, 1]
def emitStacks : Fin 4 → Fin 64 := ![Port.source, 2, Port.output, 0]

theorem unionStacks_injective : Function.Injective unionStacks := by decide
theorem emitStacks_injective : Function.Injective emitStacks := by decide

abbrev unionCall : Code := .call (ProgramLinking.liftProgram
  (PreprocessingBits.wordProgram .union) (GreedyRoundProgram.registers (by decide)) unionStacks)

abbrev emitCall : Code := .call (ProgramLinking.liftProgram
  SubexpNormalizeProgram.emitRecordProgram (GreedyRoundProgram.registers (by decide)) emitStacks)

/-- Recompute the final active mask and form accepted union active with the
actual Boolean-word program. The frame writer consumes the resulting forward
mask and emits the standard reversed-mask record on the outer output stream. -/
abbrev emitContainer : Code := .seq GreedyRoundProgram.buildActive
  (.seq (GreedyRoundProgram.copy GreedyRoundProgram.Port.accepted 0)
    (.seq unionCall emitCall))

def completedScratch : List (Fin 64) := inputScratch ++ [GreedyRoundProgram.Port.target]

abbrev finishFingerprint : Code :=
  CallWorkspace.reset 0 1 completedScratch GreedyRoundProgram.workRegisters

/-- Concrete selected-fingerprint code. Its full semantic execution still
depends on discharging the round contract; its code contains every physical
initialization, bounded-loop call, final union, emission and scratch erasure. -/
abbrev selectedDriver : Code := .seq initializeCommand
  (.seq (.call GreedyRoundProgram.controller) (.seq emitContainer finishFingerprint))

abbrev recordsCommand : Code := GreedyAllFingerprintsProgram.command ports selectedDriver

/-- The outer stream is obtained by a paid copy of the already materialized
small family. A real pushed false bit initializes the framed output list. -/
abbrev command : Code := .seq (GreedyRoundProgram.atom (.set 0 false))
  (.seq (GreedyRoundProgram.atom (.push Port.output 0))
    (.seq (GreedyRoundProgram.copy GreedyRoundProgram.Port.family Port.source) recordsCommand))

def program := compiled command GreedyRoundProgram.Port.family Port.output

def guardStacks : Fin 2 → Fin 64 := ![0, 1]
def fallbackStacks : Fin 6 → Fin 64 :=
  ![GreedyRoundProgram.Port.ground, 0, Port.output, Port.source,
    GreedyRoundProgram.Port.copyScratch, 2]

theorem guardStacks_injective : Function.Injective guardStacks := by decide
theorem fallbackStacks_injective : Function.Injective fallbackStacks := by decide

abbrev guardCall : Code := .call (ProgramLinking.liftProgram
  GreedySmallSizeGuardProgram.program (GreedyRoundProgram.registers (by decide)) guardStacks)

abbrev fallbackCall : Code := .call (ProgramLinking.liftProgram
  GreedyFallbackProgram.program (GreedyRoundProgram.registers (by decide)) fallbackStacks)

/-- The copies are paid, the comparison consumes the copied binary words,
and the branch uses its actual result register. -/
abbrev smallSizeTest : Code :=
  .seq (GreedyRoundProgram.copy Port.nBinary 0)
    (.seq (GreedyRoundProgram.copy Port.fourEllBinary 1) guardCall)

/-- The guard encloses the entire expensive command, including target
enumeration and canonical-family dynamic programming. The caller must link
that fixed frontend together with `Native.command` as `enumerateBuildAndGreedy`.
On the false branch, no instruction in that expensive command executes: the
actual singleton fallback serializes the available ground mask on port 51. -/
def uniformCommand (enumerateBuildAndGreedy : Code) : Code :=
  GreedyUniformFallbackProgram.command enumerateBuildAndGreedy

def uniformProgram (enumerateBuildAndGreedy : Code) :=
  compiled (uniformCommand enumerateBuildAndGreedy) GreedyRoundProgram.Port.ground Port.output

theorem uniformProgram_eq (enumerateBuildAndGreedy : Code) :
    uniformProgram enumerateBuildAndGreedy = GreedyUniformFallbackProgram.program enumerateBuildAndGreedy := rfl

end Native

end Sudoku.GreedyAllFingerprintsProgram
