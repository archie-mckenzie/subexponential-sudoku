import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.SqrtLog.SupportProgramFilter
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import Sudoku.RecoveryProgramStack

/-!
# Fixed target iteration and measured cover-record filtering

The iterator runs a fixed `Cmd`, not an unbounded semantic operation. Its
contract below requires an actual measured execution of that command for
each valid target. Instantiating this contract with the optimum-DP and
deletion-recovery composition remains a separate obligation.

Recovered masks are stored reversed inside records: the later framed parser
reverses them back to ascending candidate-index order. The final cardinality
filter is the existing fixed bit program, including copying its unary budget.
-/

namespace Sudoku.CanonicalTargetDriver

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open Subexp.TupleProgram

abbrev Word := List Bool
abbrev Records := List Word

/-- Successful recovery contributes one reversed mask to the record stream. -/
def recoveredRows (recover : Word → Option Word) (targets : Records) : Records :=
  targets.filterMap (fun target => (recover target).map List.reverse)

def prependRecovered (recover : Word → Option Word) (target out : Word) : Word :=
  match recover target with
  | none => out
  | some mask => prependRecord mask.reverse out

theorem fold_prependRecovered (recover : Word → Option Word) (targets : Records)
    (out : Word) :
    targets.foldl (fun out target => prependRecovered recover target out) out =
      appendEncoded (recoveredRows recover targets).reverse out := by
  induction targets generalizing out with
  | nil => rfl
  | cons target targets ih =>
    cases h : recover target with
    | none => simpa [prependRecovered, recoveredRows, h] using ih out
    | some mask =>
      simpa [prependRecovered, recoveredRows, h, appendEncoded,
        List.foldr_append] using ih (prependRecord mask.reverse out)

theorem recoveredRows_length_le (recover : Word → Option Word) (targets : Records) :
    (recoveredRows recover targets).length ≤ targets.length :=
  List.length_filterMap_le _ _

/-- Recovery's target key makes the physical mask records duplicate-free.
Thus the later greedy scan counts sets rather than repeated records. -/
theorem recoveredRows_nodup (recover : Word → Option Word) (key : Word → Word)
    (hkey : ∀ target mask, recover target = some mask → key mask = target)
    (targets : Records) (ht : targets.Nodup) :
    (recoveredRows recover targets).Nodup := by
  apply List.Nodup.filterMap ?_ ht
  intro left right bits hl hr
  obtain ⟨lm, hlm, hle⟩ := Option.mem_map.mp hl
  obtain ⟨rm, hrm, hre⟩ := Option.mem_map.mp hr
  have hm : lm = rm := List.reverse_injective (hle.trans hre.symm)
  subst rm
  exact (hkey left lm (Option.mem_def.mp hlm)).symm.trans
    (hkey right lm (Option.mem_def.mp hrm))

theorem recoveredRows_width (recover : Word → Option Word) (targets : Records) (m : ℕ)
    (hwidth : ∀ target ∈ targets, ∀ mask, recover target = some mask → mask.length ≤ m)
    (row : Word) (hrow : row ∈ recoveredRows recover targets) : row.length ≤ m := by
  obtain ⟨target, ht, he⟩ := List.mem_filterMap.mp hrow
  cases h : recover target with
  | none => simp [h] at he
  | some mask =>
    simp only [h, Option.map_some, Option.some.injEq] at he
    rw [← he, List.length_reverse]
    exact hwidth target ht mask h

theorem records_bits_le (rows : Records) (m : ℕ)
    (hwidth : ∀ row ∈ rows, row.length ≤ m) :
    (ProgramEncoding.encodeRecords rows).length ≤ (2 * m + 2) * rows.length + 1 := by
  simpa only [Nat.add_comm] using ProgramEncoding.encodeRecords_length_le rows m hwidth

/-- Physical emission consumes a forward mask and stores a reversed payload.
This uses a fixed escape program, with all frame markers explicitly pushed. -/
abbrev emit {r s : ℕ} (p : RecordPrograms.Ports r s) : Cmd r s :=
  .seq (pushConst p.payload p.tag false)
    (.seq (escape p) (pushConst p.payload p.tag true))

def emitted {r s : ℕ} (p : RecordPrograms.Ports r s) (a : State r s) : State r s :=
  pushedState p.payload p.tag true
    (escapedState p (pushedState p.payload p.tag false a))

theorem emit_eval {r s : ℕ} (p : RecordPrograms.Ports r s) (a : State r s) :
    Eval (emit p) (5 * (a.stacks p.source).length + 7) a (emitted p a) := by
  have h := (pushConst_eval p.payload p.tag false a).seq
    ((escape_eval_state p (pushedState p.payload p.tag false a)).seq
      (pushConst_eval p.payload p.tag true
        (escapedState p (pushedState p.payload p.tag false a))))
  convert h using 1 <;>
    simp only [emitted, pushedState, Function.update_of_ne p.source_ne_payload] <;> omega

theorem emitted_payload {r s : ℕ} (p : RecordPrograms.Ports r s) (a : State r s) :
    (emitted p a).stacks p.payload =
      prependRecord (a.stacks p.source).reverse (a.stacks p.payload) := by
  simp [emitted, pushedState, escapedState, p.source_ne_payload,
    prependRecord, frame_eq_escaped, List.append_assoc]

theorem emitted_consumes {r s : ℕ} (p : RecordPrograms.Ports r s) (a : State r s) :
    (emitted p a).stacks p.source = [] := by
  simp [emitted, pushedState, escapedState, p.source_ne_payload]

/-- Generated target records contain forward masks, so the record reader
delivers a reversed mask. This paid transfer restores the DP's key order. -/
theorem restore_target_eval {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present) (target : Word) (a : State r s)
    (hin : a.stacks src = target.reverse) (hout : a.stacks dst = []) :
    ∃ b, Eval (RecoveryProgramStack.transfer src dst value present)
        (3 * target.length + 3) a b ∧ b.stacks src = [] ∧ b.stacks dst = target := by
  refine ⟨RecoveryProgramStack.transferState src dst value present a, ?_, ?_, ?_⟩
  · simpa only [hin, List.length_reverse] using
      RecoveryProgramStack.transfer_eval src dst value present hsd hvp a
  · simp [RecoveryProgramStack.transferState, StackRoutines.transferStacks, hsd]
  · simp [RecoveryProgramStack.transferState, StackRoutines.transferStacks, hin, hout]

/-- Runtime data never changes the finite syntax of this target iterator. -/
abbrev command {r s : ℕ} (p : RecordPrograms.Ports r s) (callback : Cmd r s) : Cmd r s :=
  RecordPrograms.iterate p callback

abbrev program {r s : ℕ} (p : RecordPrograms.Ports r s)
    (callback : Cmd r s) (output : Fin s) :=
  compiled (command p callback) p.source output

/-- The callback premise is a source-code execution obligation, including
recovery, physical emission and workspace cleanup. It is not a unit-cost
oracle hypothesis. -/
abbrev Callback {r s : ℕ} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (output : Fin s) (recover : Word → Option Word) (cost : Word → ℕ)
    (invariant : State r s → Prop) (validPayload : Word → Prop) : Prop :=
  RecordPrograms.CallbackContractWithOn p callback (fun _ => false) cost invariant
    (fun bits a b => b.stacks output = prependRecovered recover bits (a.stacks output))
    validPayload

theorem command_eval {r s : ℕ} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (output : Fin s) (hos : output ≠ p.source) (hop : output ≠ p.payload)
    (recover : Word → Option Word) (cost : Word → ℕ)
    (invariant : State r s → Prop) (validPayload : Word → Prop)
    (contract : Callback p callback output recover cost invariant validPayload)
    (targets accum : Records) (base : State r s)
    (hvalid : ∀ bits ∈ targets, validPayload bits) (hi : invariant base)
    (hout : base.stacks output = ProgramEncoding.encodeRecords accum) :
    ∃ n next, n ≤ 3 + RecordPrograms.budget cost targets ∧ invariant next ∧
      (RecordPrograms.state p next false true false [] []).stacks output =
        ProgramEncoding.encodeRecords ((recoveredRows recover targets).reverse ++ accum) ∧
      Eval (command p callback) n
        (RecordPrograms.state p base (base.regs p.tag) (base.regs p.present)
          (base.regs p.found) (ProgramEncoding.encodeRecords targets) [])
        (RecordPrograms.state p next false true false [] []) := by
  obtain ⟨n, next, hn, hnxt, history, hrun⟩ :=
    RecordPrograms.iterate_run_with_on p callback (fun _ => false) cost invariant
      (fun bits a b => b.stacks output = prependRecovered recover bits (a.stacks output))
      validPayload contract targets [] base hvalid hi
      (base.regs p.tag) (base.regs p.present) (base.regs p.found)
  have hfold := history.fold_of_false (by simp) (fun a => a.stacks output)
    (fun out target => prependRecovered recover target out) (fun _ _ _ h => h)
  rw [fold_prependRecovered, hout, appendEncoded_encodeRecords] at hfold
  refine ⟨n, next, hn, hnxt, ?_, ?_⟩
  · simpa [RecordPrograms.state, hos, hop] using hfold
  · have hany : targets.any (fun _ => false) = false := by simp
    simpa only [ProgramEncoding.encodeRecords, List.append_nil, hany,
      Subexp.TupleProgram.unread_false] using hrun

theorem program_runsIn {r s : ℕ} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (output : Fin s) (hos : output ≠ p.source) (hop : output ≠ p.payload)
    (recover : Word → Option Word) (cost : Word → ℕ)
    (invariant : State r s → Prop) (validPayload : Word → Prop)
    (contract : Callback p callback output recover cost invariant validPayload)
    (targets accum : Records) (base : State r s)
    (hvalid : ∀ bits ∈ targets, validPayload bits) (hi : invariant base)
    (hout : base.stacks output = ProgramEncoding.encodeRecords accum) :
    ∃ next, invariant next ∧
      (RecordPrograms.state p next false true false [] []).stacks output =
        ProgramEncoding.encodeRecords ((recoveredRows recover targets).reverse ++ accum) ∧
      RunsIn (program p callback output) (4 + RecordPrograms.budget cost targets)
        ((RecordPrograms.state p base (base.regs p.tag) (base.regs p.present)
          (base.regs p.found) (ProgramEncoding.encodeRecords targets) []).withPC
          (some (program p callback output).entry))
        ((RecordPrograms.state p next false true false [] []).withPC none) := by
  obtain ⟨n, next, hn, hnxt, he, ht⟩ :=
    command_eval p callback output hos hop recover cost invariant validPayload
      contract targets accum base hvalid hi hout
  exact ⟨next, hnxt, he, n + 1, by omega, compiled_halt_trace ht p.source output⟩

theorem iteration_budget_le (cost : Word → ℕ) (targets : Records) (n T : ℕ)
    (hn : ∀ target ∈ targets, target.length ≤ n)
    (hT : ∀ target ∈ targets, cost target ≤ T) :
    4 + RecordPrograms.budget cost targets ≤ 4 + targets.length * (6 * n + T + 7) := by
  apply Nat.add_le_add_left
  induction targets with
  | nil => simp [RecordPrograms.budget]
  | cons target targets ih =>
    have hh := hn target List.mem_cons_self
    have ht := hT target List.mem_cons_self
    have hr := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
      (fun x hx => hT x (List.mem_cons_of_mem _ hx))
    simp only [RecordPrograms.budget, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Primitive lifting of the actual fixed target iterator. The callback
contract remains visible until the concrete DP/recovery assembly supplies it. -/
theorem primitive_targets {r s : ℕ} (p : RecordPrograms.Ports r s) (callback : Cmd r s)
    (output : Fin s) (hos : output ≠ p.source) (hop : output ≠ p.payload)
    (recover : Word → Option Word) (cost : Word → ℕ)
    (invariant : State r s → Prop) (validPayload : Word → Prop)
    (contract : Callback p callback output recover cost invariant validPayload)
    (targets accum : Records) (base : State r s) (n T : ℕ)
    (hvalid : ∀ bits ∈ targets, validPayload bits) (hi : invariant base)
    (hout : base.stacks output = ProgramEncoding.encodeRecords accum)
    (hn : ∀ target ∈ targets, target.length ≤ n)
    (hT : ∀ target ∈ targets, cost target ≤ T) :
    ∃ next,
      (RecordPrograms.state p next false true false [] []).stacks output =
        ProgramEncoding.encodeRecords ((recoveredRows recover targets).reverse ++ accum) ∧
      Computation.RunsIn (primitive (program p callback output)).step
        (primitiveOverhead (program p callback output) *
          (4 + targets.length * (6 * n + T + 7)))
        (primitiveCfg (program p callback output)
          ((RecordPrograms.state p base (base.regs p.tag) (base.regs p.present)
            (base.regs p.found) (ProgramEncoding.encodeRecords targets) []).withPC
              (some (program p callback output).entry)))
        (primitiveCfg (program p callback output)
          ((RecordPrograms.state p next false true false [] []).withPC none)) := by
  obtain ⟨next, _, ho, hr⟩ := program_runsIn p callback output hos hop recover cost
    invariant validPayload contract targets accum base hvalid hi hout
  refine ⟨next, ho, (primitive_execution _ hr).mono ?_⟩
  exact Nat.mul_le_mul_left _ (iteration_budget_le cost targets n T hn hT)

/-- The already implemented bounded-weight filter is exactly the required
cover-size filter when its strict unary budget has length `ell + 1`. -/
theorem keep_iff (ell : ℕ) (mask : Word) :
    SqrtLog.SupportProgram.Filter.keep (ell + 1) mask.reverse =
      decide (mask.count true ≤ ell) := by
  simp only [SqrtLog.SupportProgram.Filter.keep, List.count_reverse, Nat.lt_succ_iff]

/-- Iteration and cardinality filtering each reverse record order. Their
composition therefore returns the retained targets in their original order. -/
theorem filtered_order (recover : Word → Option Word) (targets : Records) (ell : ℕ) :
    (((recoveredRows recover targets).reverse.filter
      (SqrtLog.SupportProgram.Filter.keep (ell + 1))).reverse) =
        (recoveredRows recover targets).filter
          (SqrtLog.SupportProgram.Filter.keep (ell + 1)) := by
  simp only [List.filter_reverse, List.reverse_reverse]

theorem filtered_nodup (recover : Word → Option Word) (key : Word → Word)
    (hkey : ∀ target mask, recover target = some mask → key mask = target)
    (targets : Records) (ht : targets.Nodup) (ell : ℕ) :
    (((recoveredRows recover targets).reverse.filter
      (SqrtLog.SupportProgram.Filter.keep (ell + 1))).reverse).Nodup := by
  rw [filtered_order]
  exact (recoveredRows_nodup recover key hkey targets ht).filter _

/-- Actual primitive execution of the final cardinality filter. The unary
budget is preserved, copied and scanned by the fixed source program. -/
theorem filter_primitive (ell m : ℕ) (rows accum : Records)
    (base : SqrtLog.SupportProgram.Filter.Data)
    (hi : SqrtLog.SupportProgram.Filter.invariant (List.replicate (ell + 1) false) base)
    (hin : base.stacks 0 = ProgramEncoding.encodeRecords rows)
    (hp : base.stacks 1 = [])
    (hout : base.stacks 4 = ProgramEncoding.encodeRecords accum)
    (hm : ∀ row ∈ rows, row.length ≤ m) :
    ∃ next : SqrtLog.SupportProgram.Filter.Data, next.stacks 0 = [] ∧ next.stacks 1 = [] ∧
      next.stacks 4 = ProgramEncoding.encodeRecords
        ((rows.filter (SqrtLog.SupportProgram.Filter.keep (ell + 1))).reverse ++ accum) ∧
      Computation.RunsIn (primitive SqrtLog.SupportProgram.Filter.program).step
        (primitiveOverhead SqrtLog.SupportProgram.Filter.program *
          (4 + (36 * m + 30 * (ell + 1) + 37) * rows.length))
        (primitiveCfg SqrtLog.SupportProgram.Filter.program
          (base.withPC (some SqrtLog.SupportProgram.Filter.program.entry)))
        (primitiveCfg SqrtLog.SupportProgram.Filter.program (next.withPC none)) := by
  obtain ⟨next, _, h0, h1, h4, hr⟩ :=
    SqrtLog.SupportProgram.Filter.program_runsIn (List.replicate (ell + 1) false)
      rows accum base hi hin hp hout
  have hb := SqrtLog.SupportProgram.Filter.cost_bound
    (List.replicate (ell + 1) false) rows m hm
  simp only [List.length_replicate] at h4 hb
  refine ⟨next, h0, h1, h4, (primitive_execution _ hr).mono ?_⟩
  apply Nat.mul_le_mul_left
  omega

end Sudoku.CanonicalTargetDriver
