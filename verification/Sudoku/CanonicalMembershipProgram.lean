import Sudoku.CanonicalRecordEmitter
import Sudoku.RecoveryProgramStack
import OAI.Algorithms.SubexponentialSAT.ExecClauseRelationScan
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# Native membership and canonical-record emission

One fixed Boolean-stack command copies the materialized formula, invokes the
upstream clause-equivalence scan, clears the unused scan suffix, and emits a
matching query into a reversed output stream. The original formula survives.
Every copy, scan, cleanup, and emitted bit is included in an actual execution.
-/

namespace Sudoku.CanonicalMembershipProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 15 40
abbrev Code := Cmd 15 40
abbrev Clause := ExecClauseRelationScan.Clause
abbrev Formula := ExecClauseRelationScan.Formula

def scanPort (i : Fin 12) : Fin 40 := ⟨17 + i.val, by omega⟩

theorem scanPort_injective : Function.Injective scanPort := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [scanPort] at this
  omega

def restrict (d : Data) : ExecClauseRelationScan.Data :=
  ⟨d.regs, d.stacks ∘ scanPort⟩

private theorem embed_restrict (d : Data) :
    embedState id scanPort d (restrict d) = d := by
  apply SubexpScanPrimitives.embedState_eq id scanPort Function.injective_id
    scanPort_injective d d (restrict d)
  · intro i; rfl
  · intro i; rfl
  · intro j hj
    exact False.elim (hj ⟨j, rfl⟩)
  · intro j _; rfl

/-- The nine work stacks used internally by the clause relation routine. -/
def clean (d : Data) : Prop :=
  ∀ i : Fin 9, d.stacks (scanPort (Fin.castAdd 3 i)) = []

def ready (d : Data) : Prop :=
  clean d ∧ d.stacks 2 = [] ∧ d.stacks 27 = [] ∧ d.stacks 28 = []

def found (F : Formula) (Q : Clause) : Bool :=
  F.any (fun C => ExecClauseRelationScan.test .equivalent C Q)

theorem found_true_iff (F : Formula) (Q : Clause) :
    found F Q = true ↔ ∃ C ∈ F, ExecCNF.clauseSet C = ExecCNF.clauseSet Q :=
  ExecClauseRelationScan.equivalent_true_iff F Q

abbrev scan : Code := .call (ProgramLinking.liftProgram
  (ExecClauseRelationScan.program .equivalent) id scanPort)

/-- The lifted scan changes only its source suffix and one-bit result stack.
Its query and every stack outside the assigned ports remain intact. -/
theorem scan_eval (F : Formula) (Q : Clause) (d : Data)
    (hs : d.stacks 27 = ExecClauseRelationScan.encodeFormula F)
    (hq : d.stacks 26 = ExecClauseRelationScan.encodeClause Q)
    (hp : d.stacks 28 = []) (hw : clean d) :
    ∃ n ≤ ExecClauseRelationScan.bound F Q, ∃ e : Data,
      Eval scan n d e ∧ e.regs 14 = found F Q ∧
      e.stacks = Function.update (Function.update d.stacks 27 (e.stacks 27))
        28 [found F Q] ∧
      (e.stacks 27).length ≤ (ExecClauseRelationScan.encodeFormula F).length := by
  have hv : ExecClauseRelationScan.invariant Q (restrict d) := ⟨hq, hw⟩
  obtain ⟨n, hn, e, he, heclean, hefound, heoutput, hetail⟩ :=
    ExecClauseRelationScan.program_call .equivalent F Q (restrict d) hs hp hv
  have htrace : Trace (ExecClauseRelationScan.program .equivalent) n
      ((restrict d).withPC (some (ExecClauseRelationScan.program .equivalent).entry))
      (e.withPC none) := by
    cases he with
    | call _ ht => exact ht
  have hlift := eval_call_lifted (ExecClauseRelationScan.program .equivalent)
    id scanPort d Function.injective_id scanPort_injective htrace
  rw [embed_restrict] at hlift
  let z := embedState id scanPort d e
  have hstack (i : Fin 12) : z.stacks (scanPort i) = e.stacks i :=
    embedState_stack id scanPort d e scanPort_injective i
  have hreg (i : Fin 15) : z.regs i = e.regs i :=
    embedState_register id scanPort d e Function.injective_id i
  have hframe (j : Fin 40) (hj27 : j ≠ 27) (hj28 : j ≠ 28) :
      z.stacks j = d.stacks j := by
    by_cases hj : ∃ i, scanPort i = j
    · obtain ⟨i, rfl⟩ := hj
      by_cases hi : i.val < 9
      · let k : Fin 9 := ⟨i.val, hi⟩
        have hk : Fin.castAdd 3 k = i := Fin.ext rfl
        exact (hstack i).trans ((hk ▸ heclean.2 k).trans (hk ▸ hw k).symm)
      · have hi9 : i = 9 := by
          apply Fin.ext
          have h27 : i.val ≠ 10 := by
            intro h
            exact hj27 (Fin.ext (by simp [scanPort, h]))
          have h28 : i.val ≠ 11 := by
            intro h
            exact hj28 (Fin.ext (by simp [scanPort, h]))
          omega
        subst i
        exact (hstack 9).trans (heclean.1.trans hq.symm)
    · exact embedState_stack_frame id scanPort d e j hj
  refine ⟨n, hn, z, hlift, (hreg 14).trans hefound, ?_, ?_⟩
  · funext j
    by_cases hj28 : j = 28
    · subst j
      have hh := (hstack 11).trans heoutput
      rw [show scanPort (11 : Fin 12) = (28 : Fin 40) by decide] at hh
      simpa only [Function.update_same, found] using hh
    · by_cases hj27 : j = 27
      · subst j; simp
      · simpa only [Function.update_of_ne hj28, Function.update_of_ne hj27] using
          hframe j hj27 hj28
  · have hh := hetail
    rw [← hstack 10, show scanPort (10 : Fin 12) = (27 : Fin 40) by decide] at hh
    exact hh

abbrev copyFormula : Code := RecoveryProgramStack.copy 15 27 2 0 1

def copied (d : Data) : Data := RecoveryProgramStack.copyState 15 27 0 1 d

theorem copyFormula_eval (d : Data) (htmp : d.stacks 2 = []) :
    Eval copyFormula (7 * (d.stacks 15).length + 5) d (copied d) :=
  RecoveryProgramStack.copy_eval 15 27 2 0 1
    (by decide) (by decide) (by decide) (by decide) d htmp

theorem copied_stacks (d : Data) (hdst : d.stacks 27 = []) :
    (copied d).stacks = Function.update d.stacks 27 (d.stacks 15) := by
  simp [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hdst]

abbrev clear (src : Fin 40) : Code := .call (StackRoutines.clearProgram src 0 1)

def cleared (src : Fin 40) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks src []⟩

theorem clear_eval (src : Fin 40) (d : Data) :
    Eval (clear src) (2 * (d.stacks src).length + 3) d (cleared src d) := by
  apply Eval.call
  exact ListRegisterProgram.clear_run src 0 1 d.regs d.stacks

@[simp] theorem cleared_found (src : Fin 40) (d : Data) :
    (cleared src d).regs 14 = d.regs 14 := by
  simp [cleared, readRegs]

abbrev membership : Code :=
  .seq copyFormula (.seq scan (.seq (clear 27) (clear 28)))

/-- Preserving membership includes copying the formula and clearing both the
unscanned suffix and the physically emitted answer bit. -/
theorem membership_eval (F : Formula) (Q : Clause) (d : Data)
    (hf : d.stacks 15 = ExecClauseRelationScan.encodeFormula F)
    (hq : d.stacks 26 = ExecClauseRelationScan.encodeClause Q) (hr : ready d) :
    ∃ n ≤ 700 * ((ExecClauseRelationScan.encodeFormula F).length + 1) *
        ((ExecClauseRelationScan.encodeClause Q).length + 1), ∃ e : Data,
      Eval membership n d e ∧ e.stacks = d.stacks ∧ e.regs 14 = found F Q := by
  have hc := copied_stacks d hr.2.2.1
  have hs : (copied d).stacks 27 = ExecClauseRelationScan.encodeFormula F := by
    simp [hc, hf]
  have hq' : (copied d).stacks 26 = ExecClauseRelationScan.encodeClause Q := by
    simpa [hc] using hq
  have hp : (copied d).stacks 28 = [] := by simpa [hc] using hr.2.2.2
  have hw : clean (copied d) := by
    intro i
    have hi : scanPort (Fin.castAdd 3 i) ≠ (27 : Fin 40) := by
      intro h
      have := congrArg Fin.val h
      change 17 + i.val = 27 at this
      omega
    simpa [hc, hi] using hr.1 i
  obtain ⟨n, hn, e, he, hflag, hstacks, htail⟩ := scan_eval F Q (copied d) hs hq' hp hw
  let z := cleared 28 (cleared 27 e)
  have hrestored : z.stacks = d.stacks := by
    funext j
    by_cases hj28 : j = 28
    · subst j; simp [z, cleared, hr.2.2.2]
    · by_cases hj27 : j = 27
      · subst j; simp [z, cleared, hr.2.2.1]
      · have heq : e.stacks j = (copied d).stacks j := by
          have hh := congrArg (fun stk => stk j) hstacks
          simpa only [Function.update_of_ne hj28, Function.update_of_ne hj27] using hh
        have hcopy : (copied d).stacks j = d.stacks j := by
          have hh := congrArg (fun stk => stk j) hc
          simpa only [Function.update_of_ne hj27] using hh
        simpa only [z, cleared, Function.update_of_ne hj28,
          Function.update_of_ne hj27] using heq.trans hcopy
  have he28 : e.stacks 28 = [found F Q] := by
    have hh := congrArg (fun stk => stk (28 : Fin 40)) hstacks
    simpa only [Function.update_same] using hh
  have hlen28 : ((cleared 27 e).stacks 28).length = 1 := by
    simp only [cleared, Function.update_of_ne (by decide : (28 : Fin 40) ≠ 27),
      he28, List.length_cons, List.length_nil]
  have hex := (copyFormula_eval d hr.2.1).seq
    (he.seq ((clear_eval 27 e).seq (clear_eval 28 (cleared 27 e))))
  refine ⟨(7 * (d.stacks 15).length + 5) +
      (n + ((2 * (e.stacks 27).length + 3) +
        (2 * ((cleared 27 e).stacks 28).length + 3))), ?_, z, hex, hrestored, ?_⟩
  · rw [hf, hlen28]
    dsimp [ExecClauseRelationScan.bound] at hn
    have hF : (ExecClauseRelationScan.encodeFormula F).length + 1 ≤
        ((ExecClauseRelationScan.encodeFormula F).length + 1) *
          ((ExecClauseRelationScan.encodeClause Q).length + 1) := by
      exact Nat.le_mul_of_pos_right _ (by omega)
    nlinarith only [hn, htail, hF]
  · exact (cleared_found 28 (cleared 27 e)).trans ((cleared_found 27 e).trans hflag)

abbrev emitOrDiscard : Code :=
  .ite 14 CanonicalRecordEmitter.command (clear 26)

def output (F : Formula) (Q : Clause) (out : List Bool) : List Bool :=
  if found F Q then
    (true :: Encoding.frame (ExecClauseRelationScan.encodeClause Q)).reverse ++ out
  else out

theorem emitOrDiscard_eval (F : Formula) (Q : Clause) (d : Data)
    (hq : d.stacks 26 = ExecClauseRelationScan.encodeClause Q)
    (hflag : d.regs 14 = found F Q) :
    ∃ n ≤ 4 * (ExecClauseRelationScan.encodeClause Q).length + 7, ∃ e : Data,
      Eval emitOrDiscard n d e ∧
      e.stacks = Function.update (Function.update d.stacks 26 []) 1
        (output F Q (d.stacks 1)) := by
  cases hfound : found F Q with
  | false =>
    refine ⟨2 * (d.stacks 26).length + 3 + 1, by rw [hq]; omega,
      cleared 26 d, Eval.ite_false (hflag.trans hfound) (clear_eval 26 d), ?_⟩
    funext j
    by_cases hj : j = 1 <;> simp [cleared, output, hfound, hj]
  | true =>
    refine ⟨4 * (d.stacks 26).length + 6 + 1, by rw [hq],
      CanonicalRecordEmitter.result d,
      Eval.ite_true (hflag.trans hfound) (CanonicalRecordEmitter.command_eval d), ?_⟩
    simpa only [CanonicalRecordEmitter.result_stacks, hq, output, hfound, if_true]

abbrev command : Code := .seq membership emitOrDiscard

/-- A fixed native membership-and-emission command, with no external cost or
execution premise. Its temporary stacks are physically restored. -/
theorem command_eval (F : Formula) (Q : Clause) (d : Data)
    (hf : d.stacks 15 = ExecClauseRelationScan.encodeFormula F)
    (hq : d.stacks 26 = ExecClauseRelationScan.encodeClause Q) (hr : ready d) :
    ∃ n ≤ 1000 * ((ExecClauseRelationScan.encodeFormula F).length + 1) *
        ((ExecClauseRelationScan.encodeClause Q).length + 1), ∃ e : Data,
      Eval command n d e ∧
      e.stacks = Function.update (Function.update d.stacks 26 []) 1
        (output F Q (d.stacks 1)) := by
  obtain ⟨n, hn, e, he, hes, hef⟩ := membership_eval F Q d hf hq hr
  obtain ⟨m, hm, z, hz, hzs⟩ := emitOrDiscard_eval F Q e (by simpa [hes] using hq) hef
  refine ⟨n + m, ?_, z, he.seq hz, ?_⟩
  · have hQ : (ExecClauseRelationScan.encodeClause Q).length + 1 ≤
        ((ExecClauseRelationScan.encodeFormula F).length + 1) *
          ((ExecClauseRelationScan.encodeClause Q).length + 1) := by
      exact Nat.le_mul_of_pos_left _ (by omega)
    nlinarith only [hn, hm, hQ]
  · simpa only [hes] using hzs

def program := compiled command 15 1

theorem program_runsIn (F : Formula) (Q : Clause) (d : Data)
    (hf : d.stacks 15 = ExecClauseRelationScan.encodeFormula F)
    (hq : d.stacks 26 = ExecClauseRelationScan.encodeClause Q) (hr : ready d) :
    ∃ e : Data,
      RunsIn program (1000 * ((ExecClauseRelationScan.encodeFormula F).length + 1) *
        ((ExecClauseRelationScan.encodeClause Q).length + 1) + 1)
        (d.withPC (some program.entry)) (e.withPC none) ∧
      e.stacks = Function.update (Function.update d.stacks 26 []) 1
        (output F Q (d.stacks 1)) := by
  obtain ⟨n, hn, e, he, hs⟩ := command_eval F Q d hf hq hr
  exact ⟨e, ⟨n + 1, Nat.add_le_add_right hn 1, compiled_halt_trace he 15 1⟩, hs⟩

end Sudoku.CanonicalMembershipProgram
