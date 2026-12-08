import Sudoku.SmallCoverDPQueryRuntime
import Sudoku.RecoveryProgramEntry
import Sudoku.CoverSentinelProgram
import Sudoku.CoverFiniteBudgetProgram

/-!
# The concrete weighted-DP source for canonical deletion recovery

The recovery source contract is proved here for one fixed executing program.
Every membership word of the original length uses the same static family,
state basis, target and binary budget. Neither a decision oracle nor an
unimplemented machine trace is an input to these theorems.

The DP may retain high zero padding. Its returned optimum is therefore kept
as a binary word, with a proved width bound, and tested numerically.
-/

namespace Sudoku.CanonicalDPRecoverySource

open OAI.Algorithms.SubexponentialSAT
open BitProgram

abbrev Word := List Bool
abbrev Records := List Word
abbrev Family := List (Word × Word)
abbrev queryProgram := SmallCoverDPQueryProgram.program

def context (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (budget : Word) : Word :=
  SmallCoverDPQueryEntry.context (Encoding.encodeList id masks) target
    (Subexp.SelectorProgram.rawRecords family) budget sentinel

/-- Total semantic readout of the concrete DP table. The default is never
used when the requested target belongs to the supplied state basis. -/
def optimumWord (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection : Word) : Word :=
  ((SmallCoverDPQueryProgram.finalTable sentinel masks target family selection).lookup target).getD []

def backend (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (budget selection : Word) : Bool :=
  SmallCoverDPQueryReadout.answer (optimumWord sentinel masks target family selection) budget

theorem input_eq_context (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection budget : Word) :
    SmallCoverDPQueryProgram.input sentinel masks target family selection budget =
      context sentinel masks target family budget ++ selection := rfl

theorem lookup_optimum (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection : Word) (htarget : target ∈ masks) :
    (SmallCoverDPQueryProgram.finalTable sentinel masks target family selection).lookup target =
      some (optimumWord sentinel masks target family selection) := by
  have hc := SmallCoverDPFamilyBounds.runTables_complete masks target family selection
    (SmallCoverDPQueryProgram.initialTable sentinel masks)
    (SmallCoverDPQueryProgram.initial_complete sentinel masks)
  obtain ⟨bits, hbits⟩ := hc target htarget
  have hlookup : (SmallCoverDPQueryProgram.finalTable sentinel masks target family selection).lookup
      target = some bits := hbits
  simp only [optimumWord, hlookup, Option.getD_some]

theorem optimumWord_width (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (htarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    (optimumWord sentinel masks target family selection).length ≤ W + family.length :=
  SmallCoverDPRowExecution.lookup_width
    (SmallCoverDPQueryProgram.finalTable sentinel masks target family selection)
    K (W + family.length)
    (SmallCoverDPQueryRuntime.final_width sentinel masks target family selection K W hm hs hw)
    target (optimumWord sentinel masks target family selection)
    (lookup_optimum sentinel masks target family selection htarget)

/-- One source run exposes both the objective word and the numerical answer
bit, as required by the first-optimum callback. The runtime is uniform in
the selected candidate subset. -/
theorem query_trace (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection budget : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (htarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hbudget : budget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    ∃ t : ℕ, ∃ e : StructuredProgram.State 20 35,
      Trace queryProgram t
        (initial queryProgram (context sentinel masks target family budget ++ selection))
        (e.withPC none) ∧
      t ≤ SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W ∧
      e.stacks 0 = optimumWord sentinel masks target family selection ∧
      e.stacks 1 = [backend sentinel masks target family budget selection] ∧
      (e.stacks 0).length ≤ W + family.length := by
  obtain ⟨bits, hbits, e, ⟨t, ht, he⟩, h0, h1⟩ :=
    SmallCoverDPQueryRuntime.program_runs_uniform sentinel masks target family selection budget
      K W hm hcompatible hselection htarget hs hbudget hw
  have hopt : optimumWord sentinel masks target family selection = bits := by
    simp only [optimumWord, hbits, Option.getD_some]
  refine ⟨t, e, ?_, ht, h0.trans hopt.symm, ?_, ?_⟩
  · simpa only [input_eq_context] using he
  · simpa only [backend, hopt] using h1
  · rw [h0, ← hopt]
    exact optimumWord_width sentinel masks target family selection K W hm htarget hs hw

/-- The source hypothesis of the fixed recovery controller is discharged by
the complete executing weighted-DP query, for every mask of the same length. -/
theorem source_contract (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (budget : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (htarget : target ∈ masks) (hs : sentinel.length ≤ W) (hbudget : budget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    RecoveryProgram.SourceContract queryProgram
      (context sentinel masks target family budget)
      (backend sentinel masks target family budget) family.length
      (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W) := by
  intro selection hselection
  obtain ⟨t, e, he, ht, _, h1, _⟩ := query_trace sentinel masks target family selection budget
    K W hm hcompatible hselection htarget hs hbudget hw
  refine ⟨t, e, he, ht, ?_⟩
  change (e.stacks 1).head? = some (backend sentinel masks target family budget selection)
  rw [h1]
  rfl

/-- An actual complete deletion-recovery trace using the concrete DP source.
Only representation/width conditions occur as premises. -/
theorem recovery_source_trace (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection budget : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (htarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hbudget : budget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    ∃ t : ℕ, ∃ e : RecoveryProgram.Data 20 35,
      Trace (RecoveryProgramEntry.program queryProgram) t
        (initial (RecoveryProgramEntry.program queryProgram)
          (RecoveryProgramEntry.inputWord (context sentinel masks target family budget) selection))
        (e.withPC none) ∧
      t ≤ RecoveryProgramEntry.sourceBound queryProgram
        (context sentinel masks target family budget) family.length
        (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W) + 1 ∧
      e.stacks (RecoveryProgram.output 35) =
        RecoveryProgramSemantics.outputWire (backend sentinel masks target family budget) selection := by
  have hc := source_contract sentinel masks target family budget K W hm hcompatible
    htarget hs hbudget hw
  have hc' : RecoveryProgram.SourceContract queryProgram
      (context sentinel masks target family budget) (backend sentinel masks target family budget)
      selection.length (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W) := by
    simpa only [hselection] using hc
  simpa only [hselection] using
    RecoveryProgramEntry.source_trace queryProgram (context sentinel masks target family budget)
      selection (backend sentinel masks target family budget)
      (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W) hc'

/-- The concrete readout accepts its own optimum as a budget, including any
padding carried by that returned binary word. -/
theorem backend_self (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection : Word) :
    backend sentinel masks target family
      (optimumWord sentinel masks target family selection) selection = true := by
  simp only [backend, SmallCoverDPQueryReadout.answer, le_refl, decide_true]

theorem backend_at_optimum (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection bits : Word)
    (hlookup : (SmallCoverDPQueryProgram.finalTable sentinel masks target family selection).lookup
      target = some bits) :
    backend sentinel masks target family bits selection = true := by
  simp only [backend, optimumWord, hlookup, Option.getD_some,
    SmallCoverDPQueryReadout.answer, le_refl, decide_true]

/-- A recovered mask has exactly the original candidate positions. -/
theorem recovered_length (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection budget : Word) :
    (RecoveryProgramSemantics.run (backend sentinel masks target family budget) [] selection).length =
      selection.length := by
  simpa only [List.length_nil, Nat.zero_add] using
    RecoveryProgramSemantics.run_length (backend sentinel masks target family budget) [] selection

/-- The actual recovery controller receives the physically returned optimum
word. Its first query succeeds by numeric reflexivity, so it emits a true tag
and a full-length recovered mask. -/
theorem recovery_source_trace_at_optimum (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection bits : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (htarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hbits : bits.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (hlookup : (SmallCoverDPQueryProgram.finalTable sentinel masks target family selection).lookup
      target = some bits) :
    ∃ t : ℕ, ∃ e : RecoveryProgram.Data 20 35,
      Trace (RecoveryProgramEntry.program queryProgram) t
        (initial (RecoveryProgramEntry.program queryProgram)
          (RecoveryProgramEntry.inputWord (context sentinel masks target family bits) selection))
        (e.withPC none) ∧
      t ≤ RecoveryProgramEntry.sourceBound queryProgram
        (context sentinel masks target family bits) family.length
        (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W) + 1 ∧
      e.stacks (RecoveryProgram.output 35) = true ::
        RecoveryProgramSemantics.run (backend sentinel masks target family bits) [] selection ∧
      (RecoveryProgramSemantics.run (backend sentinel masks target family bits) [] selection).length =
        family.length := by
  obtain ⟨t, e, he, ht, hout⟩ := recovery_source_trace sentinel masks target family selection bits
    K W hm hcompatible hselection htarget hs hbits hw
  have hb := backend_at_optimum sentinel masks target family selection bits hlookup
  refine ⟨t, e, he, ht, ?_, ?_⟩
  · simpa [RecoveryProgramSemantics.outputWire, hb] using hout
  · exact (recovered_length sentinel masks target family selection bits).trans hselection

/-- Numeric strict-sentinel testing, valid even when the returned optimum
contains high zero padding. No equality of binary words is used. -/
theorem backend_finite_iff (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (budget selection : Word)
    (hbudget : BinaryArithmetic.toNat budget + 1 = BinaryArithmetic.toNat sentinel) :
    backend sentinel masks target family budget selection = true ↔
      BinaryArithmetic.toNat (optimumWord sentinel masks target family selection) <
        BinaryArithmetic.toNat sentinel := by
  simp only [backend, SmallCoverDPQueryReadout.answer, decide_eq_true_eq]
  omega

theorem canonical_finite_iff (masks : Records) (target : Word) (family : Family)
    (selection : Word) :
    backend (CoverSentinelProgram.word family.length) masks target family
      (CoverFiniteBudgetProgram.word family.length) selection = true ↔
      BinaryArithmetic.toNat
          (optimumWord (CoverSentinelProgram.word family.length) masks target family selection) <
        2 ^ (2 * family.length + 1) := by
  have h := backend_finite_iff (CoverSentinelProgram.word family.length) masks target family
    (CoverFiniteBudgetProgram.word family.length) selection (by
      rw [CoverSentinelProgram.word_value]
      exact CoverFiniteBudgetProgram.word_value_succ family.length)
  simpa only [CoverSentinelProgram.word_value] using h

/-- The first query uses the actual linear-width sentinel and `B-1` words.
Its returned optimum has at most `3*m+2` bits, including possible padding. -/
theorem first_optimum_trace (masks : Records) (target : Word) (family : Family)
    (selection : Word) (K : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (htarget : target ∈ masks)
    (hw : ∀ pair ∈ family, pair.2.length ≤ 2 * family.length + 2) :
    ∃ t : ℕ, ∃ e : StructuredProgram.State 20 35,
      Trace queryProgram t
        (initial queryProgram
          (context (CoverSentinelProgram.word family.length) masks target family
            (CoverFiniteBudgetProgram.word family.length) ++ selection))
        (e.withPC none) ∧
      t ≤ SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K
        (2 * family.length + 2) ∧
      e.stacks 0 = optimumWord (CoverSentinelProgram.word family.length) masks target family selection ∧
      e.stacks 1 = [backend (CoverSentinelProgram.word family.length) masks target family
        (CoverFiniteBudgetProgram.word family.length) selection] ∧
      (e.stacks 0).length ≤ 3 * family.length + 2 := by
  obtain ⟨t, e, he, ht, h0, h1, hw'⟩ := query_trace
    (CoverSentinelProgram.word family.length) masks target family selection
    (CoverFiniteBudgetProgram.word family.length) K (2 * family.length + 2)
    hm hcompatible hselection htarget (by simp only [CoverSentinelProgram.word_length, le_refl])
    (by rw [CoverFiniteBudgetProgram.word_length]; omega) hw
  exact ⟨t, e, he, ht, h0, h1, by omega⟩

/-- After the first query, the physically returned optimum can be used
unchanged as every deletion query's binary budget. Its padding is included
in the new uniform width and runtime bound. -/
theorem optimum_source_contract (masks : Records) (target : Word) (family : Family)
    (initialSelection : Word) (K : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (htarget : target ∈ masks)
    (hw : ∀ pair ∈ family, pair.2.length ≤ 2 * family.length + 2) :
    let sentinel := CoverSentinelProgram.word family.length
    let budget := optimumWord sentinel masks target family initialSelection
    RecoveryProgram.SourceContract queryProgram (context sentinel masks target family budget)
      (backend sentinel masks target family budget) family.length
      (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K
        (3 * family.length + 2)) := by
  dsimp only
  have hs : (CoverSentinelProgram.word family.length).length ≤ 2 * family.length + 2 := by
    simp only [CoverSentinelProgram.word_length, le_refl]
  have hb := optimumWord_width (CoverSentinelProgram.word family.length) masks target family
    initialSelection K (2 * family.length + 2) hm htarget hs hw
  apply source_contract _ _ _ _ _ K (3 * family.length + 2) hm hcompatible htarget
  · rw [CoverSentinelProgram.word_length]; omega
  · omega
  · intro pair hp
    have h := hw pair hp
    omega

/-- Complete recovery using the returned optimum word as the fixed budget.
The same program and the same bound handle every adaptive deletion query. -/
theorem optimum_recovery_trace (masks : Records) (target : Word) (family : Family)
    (selection : Word) (K : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (htarget : target ∈ masks)
    (hw : ∀ pair ∈ family, pair.2.length ≤ 2 * family.length + 2) :
    let sentinel := CoverSentinelProgram.word family.length
    let budget := optimumWord sentinel masks target family selection
    ∃ t : ℕ, ∃ e : RecoveryProgram.Data 20 35,
      Trace (RecoveryProgramEntry.program queryProgram) t
        (initial (RecoveryProgramEntry.program queryProgram)
          (RecoveryProgramEntry.inputWord (context sentinel masks target family budget) selection))
        (e.withPC none) ∧
      t ≤ RecoveryProgramEntry.sourceBound queryProgram
        (context sentinel masks target family budget) family.length
        (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K
          (3 * family.length + 2)) + 1 ∧
      e.stacks (RecoveryProgram.output 35) = true ::
        RecoveryProgramSemantics.run (backend sentinel masks target family budget) [] selection ∧
      (RecoveryProgramSemantics.run (backend sentinel masks target family budget) [] selection).length =
        family.length := by
  dsimp only
  have hs : (CoverSentinelProgram.word family.length).length ≤ 2 * family.length + 2 := by
    simp only [CoverSentinelProgram.word_length, le_refl]
  have hb := optimumWord_width (CoverSentinelProgram.word family.length) masks target family
    selection K (2 * family.length + 2) hm htarget hs hw
  apply recovery_source_trace_at_optimum (CoverSentinelProgram.word family.length)
    masks target family selection _ K (3 * family.length + 2)
    hm hcompatible hselection htarget
  · rw [CoverSentinelProgram.word_length]; omega
  · omega
  · intro pair hp
    have h := hw pair hp
    omega
  · exact lookup_optimum _ _ _ _ _ htarget

end Sudoku.CanonicalDPRecoverySource
