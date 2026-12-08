import Sudoku.CanonicalRecoveryCallback
import Sudoku.CanonicalCallbackRuntime
import Sudoku.CanonicalFamilyFilter

/-!
# Executing canonical-family enumeration

One fixed command iterates the generated target stream, runs the concrete
weighted-DP and deletion-recovery callback, and runs the native cardinality
filter. Its output contains reversed candidate masks inside framed records,
in the order of the successful retained targets. All call workspaces are
erased and the static data streams are preserved.
-/

namespace Sudoku.CanonicalFamilyProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Word := List Bool
abbrev Records := List Word
abbrev Family := List (Word × Word)
abbrev Data := State 32 64
abbrev Code := Cmd 32 64

abbrev iterate : Code := CanonicalTargetDriver.command
  CanonicalRecoveryCallback.iteratorPorts CanonicalRecoveryCallback.command

/-- The finite syntax is independent of every input dimension. -/
abbrev command : Code := .seq iterate CanonicalFamilyFilter.command

abbrev program := compiled command 43 58

def rows (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) : Records :=
  (CanonicalTargetDriver.recoveredRows
    (CanonicalRecoveryCallback.recover sentinel masks family selection initialBudget) masks).filter
      (SqrtLog.SupportProgram.Filter.keep limit.length)

def bound (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ) : ℕ :=
  4 + RecordPrograms.budget
    (CanonicalRecoveryCallback.cost sentinel masks family selection initialBudget K W) masks +
    CanonicalFamilyFilter.bound masks.length family.length limit.length

def inputState (base : Data) (masks : Records) : Data :=
  RecordPrograms.state CanonicalRecoveryCallback.iteratorPorts base
    (base.regs 24) (base.regs 25) (base.regs 26) (ProgramEncoding.encodeRecords masks) []

private theorem filter_invariant (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (a b : Data) (out : Word)
    (ha : CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget a)
    (hs : b.stacks = Function.update a.stacks 58 out)
    (hr : ∀ i : Fin 24, b.regs (i.castAdd 8) = false) :
    CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget b := by
  constructor
  · intro i hi
    have he : (⟨i.val, hi⟩ : Fin 24).castAdd 8 = i := Fin.ext rfl
    simpa only [he] using hr ⟨i.val, hi⟩
  · intro i hi
    have hne : i ≠ (58 : Fin 64) := by intro he; subst i; omega
    simpa [hs, hne] using ha.bankStacks i hi
  · intro i hi
    have hne : i ≠ (58 : Fin 64) := by intro he; subst i; simp at hi
    simpa [hs, hne] using ha.scratch i hi
  · simpa [hs] using ha.states
  · simpa [hs] using ha.family
  · simpa [hs] using ha.selection
  · simpa [hs] using ha.sentinel
  · simpa [hs] using ha.budget

theorem rows_length_le (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) :
    (rows sentinel masks family selection initialBudget limit).length ≤ masks.length := by
  exact (List.length_filter_le _ _).trans
    (CanonicalTargetDriver.recoveredRows_length_le _ _)

theorem rows_width (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (hselection : selection.length = family.length)
    (row : Word) (hrow : row ∈ rows sentinel masks family selection initialBudget limit) :
    row.length ≤ family.length := by
  apply CanonicalTargetDriver.recoveredRows_width _ masks family.length ?_ row
    (List.mem_of_mem_filter hrow)
  intro target _ mask hmask
  exact (CanonicalRecoveryCallback.recovered_length sentinel masks family selection
    initialBudget target mask hmask).trans hselection |>.le

/-- Every operation in this execution theorem is a fixed source command.
The hypotheses describe data and widths, and contain no execution oracle. -/
theorem command_eval (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (base : Data)
    (hi : CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit) :
    ∃ n final,
      Eval command n (inputState base masks) final ∧
      n + 1 ≤ bound sentinel masks family selection initialBudget limit K W ∧
      CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ∧
      final.stacks 58 = ProgramEncoding.encodeRecords
        (rows sentinel masks family selection initialBudget limit) := by
  let recovered := CanonicalTargetDriver.recoveredRows
    (CanonicalRecoveryCallback.recover sentinel masks family selection initialBudget) masks
  obtain ⟨n₁, next, hn₁, hnext, houtput, he₁⟩ := CanonicalTargetDriver.command_eval
    CanonicalRecoveryCallback.iteratorPorts CanonicalRecoveryCallback.command 58
    (by decide) (by decide)
    (CanonicalRecoveryCallback.recover sentinel masks family selection initialBudget)
    (CanonicalRecoveryCallback.cost sentinel masks family selection initialBudget K W)
    (fun a => CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget a ∧
      a.stacks 59 = limit) (· ∈ masks)
    (CanonicalRecoveryCallback.callback_with_limit sentinel masks family selection initialBudget
      limit K W hm hcompatible hselection hs hb hw) masks [] base (fun _ h => h)
    ⟨hi, hlimit⟩ hout
  let mid := RecordPrograms.state CanonicalRecoveryCallback.iteratorPorts next false true false [] []
  have hmid : CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget mid :=
    CanonicalRecoveryCallback.invariant_recordState sentinel masks family selection initialBudget
      next hnext.1 false true false [] []
  have hmidLimit : mid.stacks 59 = limit := by
    simpa [mid, RecordPrograms.state, CanonicalRecoveryCallback.iteratorPorts] using hnext.2
  have hmidOutput : mid.stacks 58 = ProgramEncoding.encodeRecords recovered.reverse := by
    simpa only [List.append_nil] using houtput
  have hready : CanonicalFamilyFilter.Ready mid := by
    constructor
    · intro i
      exact hmid.bankRegs (i.castAdd 8) (by change i.val < 24; exact i.isLt)
    · intro i
      exact hmid.bankStacks (i.castAdd 21) (by change i.val < 43; exact i.isLt)
    · exact hmid.scratch 56 (by simp)
  have hwidth : ∀ row ∈ recovered.reverse, row.length ≤ family.length := by
    intro row hrow
    apply CanonicalTargetDriver.recoveredRows_width _ masks family.length ?_ row
      (List.mem_reverse.mp hrow)
    intro target _ mask hmask
    exact (CanonicalRecoveryCallback.recovered_length sentinel masks family selection
      initialBudget target mask hmask).trans hselection |>.le
  obtain ⟨n₂, final, he₂, hn₂, hstacks, hregs, _⟩ :=
    CanonicalFamilyFilter.command_eval recovered.reverse limit family.length hwidth mid
      hready hmidOutput hmidLimit
  have hrows : CanonicalFamilyFilter.outputRows limit recovered.reverse =
      rows sentinel masks family selection initialBudget limit := by
    simp only [CanonicalFamilyFilter.outputRows, List.filter_reverse, List.reverse_reverse]
    rfl
  have hlength : recovered.reverse.length ≤ masks.length := by
    simpa only [List.length_reverse] using
      CanonicalTargetDriver.recoveredRows_length_le
        (CanonicalRecoveryCallback.recover sentinel masks family selection initialBudget) masks
  refine ⟨n₁ + n₂, final, he₁.seq he₂, ?_,
    filter_invariant sentinel masks family selection initialBudget mid final _ hmid hstacks hregs,
    ?_, ?_, ?_, ?_⟩
  · have hfilter : CanonicalFamilyFilter.bound recovered.reverse.length family.length limit.length ≤
        CanonicalFamilyFilter.bound masks.length family.length limit.length := by
      unfold CanonicalFamilyFilter.bound
      gcongr
    unfold bound
    omega
  · simp [hstacks, mid, RecordPrograms.state, CanonicalRecoveryCallback.iteratorPorts]
  · simp [hstacks, mid, RecordPrograms.state, CanonicalRecoveryCallback.iteratorPorts]
  · simpa [hstacks] using hmidLimit
  · simp [hstacks, hrows]

theorem program_runs (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (base : Data)
    (hi : CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit) :
    ∃ final,
      CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ∧
      final.stacks 58 = ProgramEncoding.encodeRecords
        (rows sentinel masks family selection initialBudget limit) ∧
      RunsIn program (bound sentinel masks family selection initialBudget limit K W)
        ((inputState base masks).withPC (some program.entry)) (final.withPC none) := by
  obtain ⟨n, final, he, hn, hi, h43, h44, h59, h58⟩ := command_eval sentinel masks family
    selection initialBudget limit K W hm hcompatible hselection hs hb hw base hi hout hlimit
  exact ⟨final, hi, h43, h44, h59, h58, n + 1, hn, compiled_halt_trace he 43 58⟩

theorem primitive_runs (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (base : Data)
    (hi : CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit) :
    ∃ final,
      CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ∧
      final.stacks 58 = ProgramEncoding.encodeRecords
        (rows sentinel masks family selection initialBudget limit) ∧
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program *
          bound sentinel masks family selection initialBudget limit K W)
        (BitProgram.primitiveCfg program ((inputState base masks).withPC (some program.entry)))
        (BitProgram.primitiveCfg program (final.withPC none)) := by
  obtain ⟨final, hi, h43, h44, h59, h58, hr⟩ := program_runs sentinel masks family selection
    initialBudget limit K W hm hcompatible hselection hs hb hw base hi hout hlimit
  exact ⟨final, hi, h43, h44, h59, h58, BitProgram.primitive_execution program hr⟩

end Sudoku.CanonicalFamilyProgram
