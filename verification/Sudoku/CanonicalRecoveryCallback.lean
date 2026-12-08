import Sudoku.CanonicalFirstQuery
import Sudoku.CanonicalRecoverQuery

/-!
# Concrete canonical recovery inside the target iterator

The program restores each parsed target mask to forward order, calls the
executing weighted DP with the largest finite binary budget, and branches
on its numeric answer. The successful branch invokes the fixed deletion
controller with that returned optimum, then emits the recovered mask.
All temporary data and private call workspaces are erased before the next
target is parsed.
-/

namespace Sudoku.CanonicalRecoveryCallback

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open Subexp.TupleProgram

abbrev Data := State 32 64
abbrev Code := Cmd 32 64
abbrev Word := List Bool
abbrev Records := List Word
abbrev Family := List (Word × Word)

def iteratorPorts : RecordPrograms.Ports 32 64 :=
  ⟨24, 25, 26, 43, 44, by decide, by decide, by decide, by decide⟩

abbrev restore : Code := RecoveryProgramStack.transfer 44 50 27 28

abbrev reject : Code := .seq (CallWorkspace.clearOne 53 27 28)
  (CallWorkspace.clearOne 50 27 28)

def rejected (a : Data) : Data :=
  ⟨readRegs a.regs 27 28 none, Function.update (Function.update a.stacks 53 []) 50 []⟩

theorem reject_eval (a : Data) :
    Eval reject (2 * (a.stacks 53).length + 2 * (a.stacks 50).length + 6)
      a (rejected a) := by
  have h := (CallWorkspace.clearOne_eval 53 27 28 a).seq
    (CallWorkspace.clearOne_eval 50 27 28 (CallWorkspace.clearedOne 53 27 28 a))
  convert h using 1
  · simp [CallWorkspace.clearedOne, StackRoutines.clearStacks]
    omega
  · apply congrArg₂ StructuredProgram.State.mk
    · exact (FramedWordParser.readRegs_overwrite a.regs 27 28 none none).symm
    · funext i
      simp [rejected, CallWorkspace.clearedOne, StackRoutines.clearStacks]

/-- This syntax is fixed: input dimensions occur only in runtime stack data. -/
abbrev command : Code := .seq restore
  (.seq CanonicalFirstQuery.command (.ite 29 CanonicalRecoverQuery.command reject))

def recover (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget target : Word) : Option Word :=
  if CanonicalDPRecoverySource.backend sentinel masks target family initialBudget selection then
    some (RecoveryProgramSemantics.run
      (CanonicalDPRecoverySource.backend sentinel masks target family
        (CanonicalDPRecoverySource.optimumWord sentinel masks target family selection))
      [] selection)
  else none

theorem recovered_length (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget target mask : Word)
    (h : recover sentinel masks family selection initialBudget target = some mask) :
    mask.length = selection.length := by
  unfold recover at h
  split at h
  · cases h
    exact CanonicalDPRecoverySource.recovered_length sentinel masks target family selection _
  · cases h

/-- Parser input/output ports may contain the current record stream. Every
other reusable callback workspace is empty at an iteration boundary. -/
structure Invariant (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (a : Data) : Prop where
  bankRegs : ∀ i : Fin 32, i.val < 24 → a.regs i = false
  bankStacks : ∀ i : Fin 64, i.val < 43 → a.stacks i = []
  scratch : ∀ i ∈ ([50,51,53,54,55,56,57] : List (Fin 64)), a.stacks i = []
  states : a.stacks 45 = Encoding.encodeList id masks
  family : a.stacks 46 = Subexp.SelectorProgram.rawRecords family
  selection : a.stacks 47 = selection
  sentinel : a.stacks 48 = sentinel
  budget : a.stacks 49 = initialBudget

theorem invariant_recordState (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (a : Data)
    (h : Invariant sentinel masks family selection initialBudget a)
    (v pr f : Bool) (source payload : Word) :
    Invariant sentinel masks family selection initialBudget
      (RecordPrograms.state iteratorPorts a v pr f source payload) := by
  constructor
  · intro i hi
    have h24 : i ≠ (24 : Fin 32) := by intro he; subst i; omega
    have h25 : i ≠ (25 : Fin 32) := by intro he; subst i; omega
    have h26 : i ≠ (26 : Fin 32) := by intro he; subst i; omega
    simpa [RecordPrograms.state, iteratorPorts, h24, h25, h26] using h.bankRegs i hi
  · intro i hi
    have h43 : i ≠ (43 : Fin 64) := by intro he; subst i; omega
    have h44 : i ≠ (44 : Fin 64) := by intro he; subst i; omega
    simpa [RecordPrograms.state, iteratorPorts, h43, h44] using h.bankStacks i hi
  · intro i hi
    have h43 : i ≠ (43 : Fin 64) := by
      intro he; subst i; simp at hi
    have h44 : i ≠ (44 : Fin 64) := by
      intro he; subst i; simp at hi
    simpa [RecordPrograms.state, iteratorPorts, h43, h44] using h.scratch i hi
  · simpa [RecordPrograms.state, iteratorPorts] using h.states
  · simpa [RecordPrograms.state, iteratorPorts] using h.family
  · simpa [RecordPrograms.state, iteratorPorts] using h.selection
  · simpa [RecordPrograms.state, iteratorPorts] using h.sentinel
  · simpa [RecordPrograms.state, iteratorPorts] using h.budget

def restored (a : Data) : Data := RecoveryProgramStack.transferState 44 50 27 28 a

theorem restored_stacks (a : Data) (target : Word)
    (hin : a.stacks 44 = target.reverse) (hout : a.stacks 50 = []) :
    (restored a).stacks = Function.update (Function.update a.stacks 44 []) 50 target := by
  simp [restored, RecoveryProgramStack.transferState, StackRoutines.transferStacks,
    hin, hout]

theorem restore_eval (a : Data) (target : Word) (hin : a.stacks 44 = target.reverse) :
    Eval restore (3 * target.length + 3) a (restored a) := by
  simpa only [restore, restored, hin, List.length_reverse] using
    RecoveryProgramStack.transfer_eval (44 : Fin 64) 50 (27 : Fin 32) 28
      (by decide) (by decide) a

theorem restored_ready (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (a : Data)
    (h : Invariant sentinel masks family selection initialBudget a) :
    CanonicalFirstQuery.Ready (restored a) := by
  constructor
  · intro i hi
    have h44 : i ≠ (44 : Fin 64) := by intro he; subst i; omega
    have h50 : i ≠ (50 : Fin 64) := by intro he; subst i; omega
    simpa [restored, RecoveryProgramStack.transferState, StackRoutines.transferStacks,
      h44, h50] using h.bankStacks i hi
  · intro i hi
    have h27 : i ≠ (27 : Fin 32) := by intro he; subst i; omega
    have h28 : i ≠ (28 : Fin 32) := by intro he; subst i; omega
    simpa [restored, RecoveryProgramStack.transferState, readRegs, h27, h28] using
      h.bankRegs i hi
  · intro i hi
    have h44 : i ≠ (44 : Fin 64) := by intro he; subst i; simp at hi
    have h50 : i ≠ (50 : Fin 64) := by intro he; subst i; simp at hi
    have hs : i ∈ ([50,51,53,54,55,56,57] : List (Fin 64)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    simpa [restored, RecoveryProgramStack.transferState, StackRoutines.transferStacks,
      h44, h50] using h.scratch i hs

theorem restored_fields (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget target : Word) (a : Data)
    (h : Invariant sentinel masks family selection initialBudget a)
    (hin : a.stacks 44 = target.reverse) :
    CanonicalFirstQuery.Fields sentinel masks target family selection initialBudget (restored a) := by
  have hs := restored_stacks a target hin (h.scratch 50 (by simp))
  constructor
  · simpa [hs] using h.states
  · simpa [hs] using h.family
  · simpa [hs] using h.selection
  · simpa [hs] using h.sentinel
  · simpa [hs] using h.budget
  · simp [hs]

theorem finish_invariant (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (a b : Data) (out : Word)
    (h : Invariant sentinel masks family selection initialBudget a)
    (hs : b.stacks = Function.update (Function.update a.stacks 44 []) 58 out)
    (hr : ∀ i : Fin 32, i.val < 24 → b.regs i = false) :
    Invariant sentinel masks family selection initialBudget b := by
  constructor
  · exact hr
  · intro i hi
    have h44 : i ≠ (44 : Fin 64) := by intro he; subst i; omega
    have h58 : i ≠ (58 : Fin 64) := by intro he; subst i; omega
    simpa [hs, h44, h58] using h.bankStacks i hi
  · intro i hi
    have h44 : i ≠ (44 : Fin 64) := by intro he; subst i; simp at hi
    have h58 : i ≠ (58 : Fin 64) := by intro he; subst i; simp at hi
    simpa [hs, h44, h58] using h.scratch i hi
  · simpa [hs] using h.states
  · simpa [hs] using h.family
  · simpa [hs] using h.selection
  · simpa [hs] using h.sentinel
  · simpa [hs] using h.budget

def cost (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (K W : ℕ) (target : Word) : ℕ :=
  3 * target.length + 3 +
    CanonicalFirstQuery.allowance sentinel masks target family selection initialBudget K W + 1 +
    CanonicalRecoverQuery.budget sentinel masks target family
      (CanonicalDPRecoverySource.optimumWord sentinel masks target family selection)
      K (W + family.length) +
    2 * (CanonicalDPRecoverySource.optimumWord sentinel masks target family selection).length +
    2 * target.length + 6

/-- The iterator's callback premise is discharged by the concrete weighted
DP and recovery machines. Only finite input representation and width
conditions remain; there is no assumed execution of a backend or callback. -/
theorem callback_full_contract (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    RecordPrograms.CallbackContractWithOn iteratorPorts command (fun _ => false)
      (cost sentinel masks family selection initialBudget K W)
      (Invariant sentinel masks family selection initialBudget)
      (fun target a b => b.stacks 58 = CanonicalTargetDriver.prependRecovered
        (recover sentinel masks family selection initialBudget) target (a.stacks 58) ∧
        b.stacks 59 = a.stacks 59) (· ∈ masks) := by
  intro target tail base htarget hbase
  let a := RecordPrograms.state iteratorPorts base false true false tail target.reverse
  have ha : Invariant sentinel masks family selection initialBudget a :=
    invariant_recordState sentinel masks family selection initialBudget base hbase
      false true false tail target.reverse
  have ha44 : a.stacks 44 = target.reverse := by simp [a, iteratorPorts, RecordPrograms.state]
  have ha50 : a.stacks 50 = [] := ha.scratch 50 (by simp)
  have ha53 : a.stacks 53 = [] := ha.scratch 53 (by simp)
  have hr := restore_eval a target ha44
  have hrst := restored_stacks a target ha44 ha50
  obtain ⟨bits, hlookup, hbits, n₁, b, h₁, hn₁, hbs, hb29, hbr, hbframe⟩ :=
    CanonicalFirstQuery.command_eval sentinel masks target family selection initialBudget K W
      (restored a) (restored_ready sentinel masks family selection initialBudget a ha)
      (restored_fields sentinel masks family selection initialBudget target a ha ha44)
      hm (hcompatible target htarget) hselection htarget hs hb hw
  have hopt : bits = CanonicalDPRecoverySource.optimumWord sentinel masks target family selection := by
    simp only [CanonicalDPRecoverySource.optimumWord, hlookup, Option.getD_some]
  subst bits
  let optimum := CanonicalDPRecoverySource.optimumWord sentinel masks target family selection
  let out := CanonicalTargetDriver.prependRecovered
    (recover sentinel masks family selection initialBudget) target (base.stacks 58)
  have hreg (j : Fin 32) (hj : j ∈ ([24,25,26] : List (Fin 32))) : b.regs j = a.regs j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;>
      rw [hbframe _ (by decide) (by decide) (by decide) (by decide)] <;>
      simp [restored, RecoveryProgramStack.transferState, readRegs]
  have hbody : ∃ n c, Eval command n a c ∧
      n ≤ cost sentinel masks family selection initialBudget K W target ∧
      c.stacks = Function.update (Function.update a.stacks 44 []) 58 out ∧
      (∀ i : Fin 32, i.val < 24 → c.regs i = false) ∧
      (∀ j ∈ ([24,25,26] : List (Fin 32)), c.regs j = a.regs j) := by
    cases hflag : CanonicalDPRecoverySource.backend sentinel masks target family initialBudget selection with
    | false =>
      have hg : b.regs 29 = false := by
        simpa only [CanonicalDPRecoverySource.backend] using hb29.trans hflag
      have hc := reject_eval b
      have he := hr.seq (h₁.seq
        (Eval.ite_false (yes := CanonicalRecoverQuery.command) hg hc))
      refine ⟨(3 * target.length + 3) +
          (n₁ + ((2 * (b.stacks 53).length + 2 * (b.stacks 50).length + 6) + 1)),
        rejected b, he, ?_, ?_, ?_, ?_⟩
      · have hb53 : b.stacks 53 = optimum := by simp [hbs, optimum]
        have hb50 : b.stacks 50 = target := by simp [hbs, hrst]
        rw [hb53, hb50]
        dsimp only [optimum]
        unfold cost
        omega
      · funext i
        have hout : out = a.stacks 58 := by
          simp [out, recover, hflag, CanonicalTargetDriver.prependRecovered,
            a, iteratorPorts, RecordPrograms.state]
        by_cases hi44 : i = 44 <;> by_cases hi50 : i = 50 <;>
          by_cases hi53 : i = 53 <;> by_cases hi58 : i = 58 <;>
          simp [rejected, hbs, hrst, ha50, ha53, hout, hi44, hi50, hi53, hi58]
      · intro i hi
        have h27 : i ≠ (27 : Fin 32) := by intro he; subst i; omega
        have h28 : i ≠ (28 : Fin 32) := by intro he; subst i; omega
        simpa [rejected, readRegs, h27, h28] using hbr i hi
      · intro j hj
        have hj27 : j ≠ (27 : Fin 32) := by intro he; subst j; simp at hj
        have hj28 : j ≠ (28 : Fin 32) := by intro he; subst j; simp at hj
        simpa [rejected, readRegs, hj27, hj28] using hreg j hj
    | true =>
      have hg : b.regs 29 = true := by
        simpa only [CanonicalDPRecoverySource.backend] using hb29.trans hflag
      have hready : CanonicalRecoverQuery.Ready b := by
        constructor
        · intro i
          exact hbr (CanonicalRecoverQuery.register i) (by change i.val < 24; exact i.isLt)
        · intro i
          have hi43 : (CanonicalRecoverQuery.stack i).val < 43 := by
            change i.val < 43
            exact i.isLt
          have hi44 : CanonicalRecoverQuery.stack i ≠ (44 : Fin 64) := by
            intro he; rw [he] at hi43; omega
          have hi50 : CanonicalRecoverQuery.stack i ≠ (50 : Fin 64) := by
            intro he; rw [he] at hi43; omega
          have hi53 : CanonicalRecoverQuery.stack i ≠ (53 : Fin 64) := by
            intro he; rw [he] at hi43; omega
          simpa [hbs, hrst, hi44, hi50, hi53] using
            ha.bankStacks (CanonicalRecoverQuery.stack i) hi43
        · intro i hi
          have hi44 : i ≠ (44 : Fin 64) := by intro he; subst i; simp at hi
          have hi50 : i ≠ (50 : Fin 64) := by intro he; subst i; simp at hi
          have hi53 : i ≠ (53 : Fin 64) := by intro he; subst i; simp at hi
          have hh : i ∈ ([50,51,53,54,55,56,57] : List (Fin 64)) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
            tauto
          simpa [hbs, hrst, hi44, hi50, hi53] using ha.scratch i hh
      obtain ⟨n₂, c, h₂, hn₂, hcs, hcr, hcframe⟩ :=
        CanonicalRecoverQuery.command_eval sentinel masks target family selection optimum
          K (W + family.length) hm (hcompatible target htarget) hselection htarget
          (hs.trans (Nat.le_add_right W family.length)) hbits
          (fun pair hp => (hw pair hp).trans (Nat.le_add_right W family.length))
          hlookup b hready
          (by simpa [hbs, hrst] using ha.states)
          (by simpa [hbs, hrst] using ha.family)
          (by simpa [hbs, hrst] using ha.selection)
          (by simpa [hbs, hrst] using ha.sentinel)
          (by simp [hbs, hrst]) (by simp [hbs, optimum])
      refine ⟨(3 * target.length + 3) + (n₁ + (n₂ + 1)), c,
        hr.seq (h₁.seq (Eval.ite_true hg h₂)), ?_, ?_, ?_, ?_⟩
      · dsimp only [optimum] at hn₂
        unfold cost
        omega
      · have hout : out = prependRecord
            (RecoveryProgramSemantics.run
              (CanonicalDPRecoverySource.backend sentinel masks target family optimum) [] selection).reverse
            (a.stacks 58) := by
          simp [out, recover, hflag, CanonicalTargetDriver.prependRecovered,
            optimum, a, iteratorPorts, RecordPrograms.state]
        funext i
        by_cases hi44 : i = 44 <;> by_cases hi50 : i = 50 <;>
          by_cases hi53 : i = 53 <;> by_cases hi58 : i = 58 <;>
          simp [hcs, CanonicalRecoverQuery.finalStacks, hbs, hrst, ha50, ha53, hout,
            hi44, hi50, hi53, hi58]
      · intro i hi
        have he : CanonicalRecoverQuery.register ⟨i.val, hi⟩ = i := Fin.ext rfl
        simpa only [he] using hcr ⟨i.val, hi⟩
      · intro j hj
        exact (hcframe j hj).trans (hreg j hj)
  obtain ⟨n, c, he, hn, hcs, hcr, hcf⟩ := hbody
  refine ⟨n, c, hn, finish_invariant sentinel masks family selection initialBudget a c out ha hcs hcr,
    ?_, ?_⟩
  · constructor
    · simp [hcs, out]
    · simp [hcs, a, iteratorPorts, RecordPrograms.state]
  · have hcstate : RecordPrograms.state iteratorPorts c false true false tail [] = c := by
      apply RecordPrograms.state_eq_self
      · simpa [a, iteratorPorts, RecordPrograms.state] using hcf 24 (by simp)
      · simpa [a, iteratorPorts, RecordPrograms.state] using hcf 25 (by simp)
      · simpa [a, iteratorPorts, RecordPrograms.state] using hcf 26 (by simp)
      · simp [hcs, a, iteratorPorts, RecordPrograms.state]
      · simp [hcs, iteratorPorts]
    rw [hcstate]
    exact he

theorem callback_contract (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    CanonicalTargetDriver.Callback iteratorPorts command 58
      (recover sentinel masks family selection initialBudget)
      (cost sentinel masks family selection initialBudget K W)
      (Invariant sentinel masks family selection initialBudget) (· ∈ masks) := by
  intro target tail a ht hi
  obtain ⟨n, b, hn, hb, he, hr⟩ := callback_full_contract sentinel masks family selection
    initialBudget K W hm hcompatible hselection hs hb hw target tail a ht hi
  exact ⟨n, b, hn, hb, he.1, hr⟩

theorem callback_with_limit (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    CanonicalTargetDriver.Callback iteratorPorts command 58
      (recover sentinel masks family selection initialBudget)
      (cost sentinel masks family selection initialBudget K W)
      (fun a => Invariant sentinel masks family selection initialBudget a ∧ a.stacks 59 = limit)
      (· ∈ masks) := by
  intro target tail a ht hi
  obtain ⟨n, b, hn, hb, he, hr⟩ := callback_full_contract sentinel masks family selection
    initialBudget K W hm hcompatible hselection hs hb hw target tail a ht hi.1
  exact ⟨n, b, hn, ⟨hb, he.2.trans hi.2⟩, he.1, hr⟩

/-- One finite program processes the complete generated target stream. -/
abbrev program := CanonicalTargetDriver.program iteratorPorts command 58

theorem program_runs (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (base : Data) (accum : Records)
    (hi : Invariant sentinel masks family selection initialBudget base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords accum) :
    ∃ next,
      Invariant sentinel masks family selection initialBudget
        (RecordPrograms.state iteratorPorts next false true false [] []) ∧
      (RecordPrograms.state iteratorPorts next false true false [] []).stacks 59 =
        base.stacks 59 ∧
      (RecordPrograms.state iteratorPorts next false true false [] []).stacks 58 =
        ProgramEncoding.encodeRecords
          ((CanonicalTargetDriver.recoveredRows
            (recover sentinel masks family selection initialBudget) masks).reverse ++ accum) ∧
      RunsIn program
        (4 + RecordPrograms.budget (cost sentinel masks family selection initialBudget K W) masks)
        ((RecordPrograms.state iteratorPorts base (base.regs 24) (base.regs 25)
          (base.regs 26) (ProgramEncoding.encodeRecords masks) []).withPC (some program.entry))
        ((RecordPrograms.state iteratorPorts next false true false [] []).withPC none) := by
  obtain ⟨next, hnext, houtput, hrun⟩ := CanonicalTargetDriver.program_runsIn iteratorPorts command 58
    (by decide) (by decide) (recover sentinel masks family selection initialBudget)
    (cost sentinel masks family selection initialBudget K W)
    (fun a => Invariant sentinel masks family selection initialBudget a ∧
      a.stacks 59 = base.stacks 59) (· ∈ masks)
    (callback_with_limit sentinel masks family selection initialBudget (base.stacks 59)
      K W hm hcompatible hselection hs hb hw) masks accum base (fun _ h => h) ⟨hi, rfl⟩ hout
  refine ⟨next, invariant_recordState sentinel masks family selection initialBudget next hnext.1
    false true false [] [], ?_, houtput, hrun⟩
  simpa [RecordPrograms.state, iteratorPorts] using hnext.2

/-- Primitive execution of the fully instantiated target-recovery stage.
The two preloaded static-field streams and parameter words are explicit in
the input state; their producing stages are composed by the outer driver. -/
theorem primitive_runs (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (base : Data) (accum : Records)
    (hi : Invariant sentinel masks family selection initialBudget base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords accum) :
    ∃ next,
      Invariant sentinel masks family selection initialBudget
        (RecordPrograms.state iteratorPorts next false true false [] []) ∧
      (RecordPrograms.state iteratorPorts next false true false [] []).stacks 59 =
        base.stacks 59 ∧
      (RecordPrograms.state iteratorPorts next false true false [] []).stacks 58 =
        ProgramEncoding.encodeRecords
          ((CanonicalTargetDriver.recoveredRows
            (recover sentinel masks family selection initialBudget) masks).reverse ++ accum) ∧
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program *
          (4 + RecordPrograms.budget (cost sentinel masks family selection initialBudget K W) masks))
        (BitProgram.primitiveCfg program
          ((RecordPrograms.state iteratorPorts base (base.regs 24) (base.regs 25)
            (base.regs 26) (ProgramEncoding.encodeRecords masks) []).withPC (some program.entry)))
        (BitProgram.primitiveCfg program
          ((RecordPrograms.state iteratorPorts next false true false [] []).withPC none)) := by
  obtain ⟨next, hnext, hlimit, houtput, hrun⟩ := program_runs sentinel masks family selection initialBudget
    K W hm hcompatible hselection hs hb hw base accum hi hout
  exact ⟨next, hnext, hlimit, houtput, BitProgram.primitive_execution program hrun⟩

end Sudoku.CanonicalRecoveryCallback
