import Sudoku.RecoveryProgramStack
import Sudoku.MeasuredSATCall
import OAI.Algorithms.SubexponentialSAT.SqrtLog.SupportProgramFilter
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-!
# Native filtering of the completed canonical-family stream

The target iterator leaves reversed cover masks inside framed records on
stack58. This fixed wrapper runs the existing bitwise cardinality filter,
copies its complete output back to stack58, and erases the private filter
workspace. Stack59 holds the preserved unary strict budget `ell + 1`.
-/

namespace Sudoku.CanonicalFamilyFilter

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Word := List Bool
abbrev Records := List Word
abbrev Data := State 32 64
abbrev Code := Cmd 32 64

def register : Fin 8 → Fin 32 := Fin.castAdd 24
def stack : Fin 7 → Fin 64 := Fin.castAdd 57

theorem register_injective : Function.Injective register := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 32 => k.val) h)

theorem stack_injective : Function.Injective stack := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 64 => k.val) h)

theorem register_ne_high (i : Fin 8) (j : Fin 32) (hj : 8 ≤ j.val) : register i ≠ j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = j.val at he
  omega

theorem stack_ne_high (i : Fin 7) (j : Fin 64) (hj : 7 ≤ j.val) : stack i ≠ j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = j.val at he
  omega

theorem outside_register (j : Fin 32) (hj : 8 ≤ j.val) : ¬ ∃ i, register i = j := by
  rintro ⟨i, hi⟩
  exact register_ne_high i j hj hi

theorem outside_stack (j : Fin 64) (hj : 7 ≤ j.val) : ¬ ∃ i, stack i = j := by
  rintro ⟨i, hi⟩
  exact stack_ne_high i j hj hi

abbrev copyBudget : Code := RecoveryProgramStack.copy 59 5 56 27 28
abbrev seedOutput : Code := Subexp.TupleProgram.pushConst 4 27 false
abbrev toTemporary : Code := RecoveryProgramStack.transfer 58 56 27 28
abbrev toInput : Code := RecoveryProgramStack.transfer 56 0 27 28
abbrev filter : Code := .call
  (ProgramLinking.liftProgram SqrtLog.SupportProgram.Filter.program register stack)
abbrev copyOutput : Code := RecoveryProgramStack.copy 4 58 56 27 28
abbrev reset : Code := CallWorkspace.reset 27 28
  (MeasuredSATCall.ports stack) (MeasuredSATCall.ports register)

def command : Code := .seq copyBudget (.seq seedOutput (.seq toTemporary
  (.seq toInput (.seq filter (.seq copyOutput reset)))))

structure Ready (a : Data) : Prop where
  regs : ∀ i : Fin 24, a.regs (i.castAdd 8) = false
  work : ∀ i : Fin 43, a.stacks (i.castAdd 21) = []
  temporary : a.stacks 56 = []

def outputRows (budget : Word) (rows : Records) : Records :=
  (rows.filter (SqrtLog.SupportProgram.Filter.keep budget.length)).reverse

theorem outputRows_nodup (budget : Word) (rows : Records) (hrows : rows.Nodup) :
    (outputRows budget rows).Nodup := by
  apply List.nodup_reverse.mpr
  exact hrows.filter _

theorem outputRows_length_le (budget : Word) (rows : Records) :
    (outputRows budget rows).length ≤ rows.length := by
  simpa only [outputRows, List.length_reverse] using
    List.length_filter_le (SqrtLog.SupportProgram.Filter.keep budget.length) rows

def bound (B m J : ℕ) : ℕ := 100 * (B + 1) * (m + J + 1)

private theorem records_length_le (rows : Records) (m : ℕ)
    (hm : ∀ row ∈ rows, row.length ≤ m) :
    (ProgramEncoding.encodeRecords rows).length ≤ (2 * m + 2) * rows.length + 1 := by
  simpa only [Nat.add_comm] using ProgramEncoding.encodeRecords_length_le rows m hm

private theorem output_length_le (budget : Word) (rows : Records) (m : ℕ)
    (hm : ∀ row ∈ rows, row.length ≤ m) :
    (ProgramEncoding.encodeRecords (outputRows budget rows)).length ≤
      (2 * m + 2) * rows.length + 1 := by
  have hout : ∀ row ∈ outputRows budget rows, row.length ≤ m := by
    intro row hr
    have hmem : row ∈ rows.filter (SqrtLog.SupportProgram.Filter.keep budget.length) := by
      simpa only [outputRows, List.mem_reverse] using hr
    exact hm row (List.mem_filter.mp hmem).1
  have hl := outputRows_length_le budget rows
  exact (records_length_le _ m hout).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) 1)

/-- The complete post-loop operation executes the actual fixed filter. The
source count includes preparing both streams, all copied bits and cleanup. -/
theorem command_eval (rows : Records) (budget : Word) (m : ℕ)
    (hm : ∀ row ∈ rows, row.length ≤ m) (a : Data) (ha : Ready a)
    (hrows : a.stacks 58 = ProgramEncoding.encodeRecords rows)
    (hbudget : a.stacks 59 = budget) :
    ∃ n b, Eval command n a b ∧ n ≤ bound rows.length m budget.length ∧
      b.stacks = Function.update a.stacks 58 (ProgramEncoding.encodeRecords (outputRows budget rows)) ∧
      (∀ i : Fin 24, b.regs (i.castAdd 8) = false) ∧
      (∀ j : Fin 32, 24 ≤ j.val → j ≠ 27 → j ≠ 28 → b.regs j = a.regs j) := by
  have hz (i : Fin 43) : a.stacks (i.castAdd 21) = [] := ha.work i
  have h0 : a.stacks 0 = [] := hz 0
  have h1 : a.stacks 1 = [] := hz 1
  have h2 : a.stacks 2 = [] := hz 2
  have h3 : a.stacks 3 = [] := hz 3
  have h4 : a.stacks 4 = [] := hz 4
  have h5 : a.stacks 5 = [] := hz 5
  have h6 : a.stacks 6 = [] := hz 6
  let a₁ := RecoveryProgramStack.copyState 59 5 27 28 a
  let a₂ := Subexp.TupleProgram.pushedState 4 27 false a₁
  let a₃ := RecoveryProgramStack.transferState 58 56 27 28 a₂
  let a₄ := RecoveryProgramStack.transferState 56 0 27 28 a₃
  have h₁ := RecoveryProgramStack.copy_eval 59 5 56 27 28
    (by decide) (by decide) (by decide) (by decide) a ha.temporary
  have h₂ := Subexp.TupleProgram.pushConst_eval (4 : Fin 64) (27 : Fin 32) false a₁
  have h₃ := RecoveryProgramStack.transfer_eval (58 : Fin 64) 56 (27 : Fin 32) 28
    (by decide) (by decide) a₂
  have h₄ := RecoveryProgramStack.transfer_eval (56 : Fin 64) 0 (27 : Fin 32) 28
    (by decide) (by decide) a₃
  have hprep : a₄.stacks = Function.update (Function.update (Function.update
      (Function.update a.stacks 5 budget) 4 [false]) 58 []) 0
        (ProgramEncoding.encodeRecords rows) := by
    funext j
    by_cases hj0 : j = 0 <;> by_cases hj4 : j = 4 <;> by_cases hj5 : j = 5 <;>
      by_cases hj56 : j = 56 <;> by_cases hj58 : j = 58 <;>
      subst_vars <;>
      simp_all [a₄, a₃, a₂, a₁, RecoveryProgramStack.transferState,
        RecoveryProgramStack.copyState, StackRoutines.transferStacks,
        StackRoutines.copyStacks, Subexp.TupleProgram.pushedState, ha.temporary]
  have hprepReg (j : Fin 32) (hj27 : j ≠ 27) (hj28 : j ≠ 28) :
      a₄.regs j = a.regs j := by
    simp [a₄, a₃, a₂, a₁, RecoveryProgramStack.transferState,
      RecoveryProgramStack.copyState, Subexp.TupleProgram.pushedState, readRegs, hj27, hj28]
  let smallInput : SqrtLog.SupportProgram.Filter.Data := projectState register stack a₄
  have hlocal : smallInput.stacks = ![ProgramEncoding.encodeRecords rows, [], [], [], [false], budget, []] := by
    funext i
    fin_cases i <;>
      simp [smallInput, projectState, stack, hprep, h0, h1, h2, h3, h4, h5, h6]
  have hInv : SqrtLog.SupportProgram.Filter.invariant budget smallInput := by
    simp [SqrtLog.SupportProgram.Filter.invariant, hlocal]
  obtain ⟨small, hsmall, hs0, hs1, hs4, t, ht, htrace⟩ :=
    SqrtLog.SupportProgram.Filter.program_runsIn budget rows [] smallInput hInv
      (by simp [hlocal]) (by simp [hlocal])
      (by simp [hlocal, ProgramEncoding.encodeRecords, Encoding.encodeList])
  have hsmallStacks : small.stacks =
      ![[], [], [], [], ProgramEncoding.encodeRecords (outputRows budget rows), budget, []] := by
    rcases hsmall with ⟨hs2, hs3, hs5, hs6⟩
    funext i
    fin_cases i <;> simp_all [outputRows]
  let c := embedState register stack a₄ small
  have hcall : Eval filter t a₄ c :=
    eval_call_from_state SqrtLog.SupportProgram.Filter.program register stack a₄
      register_injective stack_injective htrace
  have hc : c.stacks = Function.update (Function.update (Function.update a.stacks 5 budget) 58 []) 4
      (ProgramEncoding.encodeRecords (outputRows budget rows)) := by
    have hsmallFrame (i : Fin 7) :
        (![[], [], [], [], ProgramEncoding.encodeRecords (outputRows budget rows), budget, []] :
          Fin 7 → Word) i =
        Function.update (Function.update (Function.update a.stacks 5 budget) 58 []) 4
          (ProgramEncoding.encodeRecords (outputRows budget rows)) (stack i) := by
      fin_cases i <;> simp [stack, h0, h1, h2, h3, h4, h5, h6]
    funext j
    by_cases hj : j.val < 7
    · let i : Fin 7 := ⟨j.val, hj⟩
      have hij : stack i = j := Fin.ext rfl
      rw [← hij, embedState_stack register stack a₄ small stack_injective i, hsmallStacks]
      exact hsmallFrame i
    · have high : 7 ≤ j.val := by omega
      have hj0 : j ≠ 0 := by intro h; subst j; norm_num at high
      have hj4 : j ≠ 4 := by intro h; subst j; norm_num at high
      have hj5 : j ≠ 5 := by intro h; subst j; norm_num at high
      rw [embedState_stack_frame register stack a₄ small j (outside_stack j high), hprep]
      by_cases hj58 : j = 58 <;> simp [hj0, hj4, hj5, hj58]
  have hc56 : c.stacks 56 = [] := by simp [hc, ha.temporary]
  let d := RecoveryProgramStack.copyState 4 58 27 28 c
  have hcopy := RecoveryProgramStack.copy_eval (4 : Fin 64) 58 56 (27 : Fin 32) 28
    (by decide) (by decide) (by decide) (by decide) c hc56
  have hd : d.stacks = Function.update (Function.update (Function.update a.stacks 5 budget) 4
      (ProgramEncoding.encodeRecords (outputRows budget rows))) 58
        (ProgramEncoding.encodeRecords (outputRows budget rows)) := by
    funext j
    by_cases hj58 : j = 58 <;> by_cases hj4 : j = 4 <;> subst_vars <;>
      simp_all [d, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hc]
  let b := CallWorkspace.resetState 27 28
    (MeasuredSATCall.ports stack) (MeasuredSATCall.ports register) d
  have hreset := CallWorkspace.reset_eval (27 : Fin 32) 28
    (MeasuredSATCall.ports stack) (MeasuredSATCall.ports register) d
  have hrun := h₁.seq (h₂.seq (h₃.seq (h₄.seq (hcall.seq (hcopy.seq hreset)))))
  let n := (7 * (a.stacks 59).length + 5) + (2 +
    ((3 * (a₂.stacks 58).length + 3) + ((3 * (a₃.stacks 56).length + 3) +
      (t + ((7 * (c.stacks 4).length + 5) +
        (CallWorkspace.clearTime 27 28 (MeasuredSATCall.ports stack) d +
          (MeasuredSATCall.ports register).length))))))
  refine ⟨n, b, hrun, ?_, ?_, ?_, ?_⟩
  · have hinputLength : (a₂.stacks 58).length = (ProgramEncoding.encodeRecords rows).length := by
      simp [a₂, a₁, Subexp.TupleProgram.pushedState, RecoveryProgramStack.copyState,
        StackRoutines.copyStacks, hrows]
    have htemporaryLength : (a₃.stacks 56).length = (ProgramEncoding.encodeRecords rows).length := by
      simp [a₃, a₂, a₁, RecoveryProgramStack.transferState, RecoveryProgramStack.copyState,
        StackRoutines.transferStacks, StackRoutines.copyStacks, Subexp.TupleProgram.pushedState,
        hrows, ha.temporary]
    have houtputLength : (c.stacks 4).length =
        (ProgramEncoding.encodeRecords (outputRows budget rows)).length := by simp [hc]
    have hsports : MeasuredSATCall.ports stack = ([0,1,2,3,4,5,6] : List (Fin 64)) := by decide
    have hsum : ((MeasuredSATCall.ports stack).map (fun j => (d.stacks j).length)).sum =
        (ProgramEncoding.encodeRecords (outputRows budget rows)).length + budget.length := by
      simp [hsports, hd, h0, h1, h2, h3, h4, h5, h6]
    have hclear := CallWorkspace.reset_time_le (27 : Fin 32) 28
      (MeasuredSATCall.ports stack) (MeasuredSATCall.ports register) d
    rw [hsum, MeasuredSATCall.ports_length, MeasuredSATCall.ports_length] at hclear
    have hfilter := SqrtLog.SupportProgram.Filter.cost_bound budget rows m hm
    have hinput := records_length_le rows m hm
    have houtput := output_length_le budget rows m hm
    dsimp only [n]
    rw [hbudget, hinputLength, htemporaryLength, houtputLength,
      MeasuredSATCall.ports_length]
    unfold bound
    nlinarith [Nat.zero_le (m * rows.length), Nat.zero_le (budget.length * rows.length)]
  · funext j
    rw [CallWorkspace.reset_stack]
    by_cases hj : j.val < 7
    · let i : Fin 7 := ⟨j.val, hj⟩
      have hij : stack i = j := Fin.ext rfl
      have hmem : j ∈ MeasuredSATCall.ports stack := by simp [← hij]
      rw [if_pos hmem]
      have hj58 : j ≠ 58 := by
        intro h
        have hv := congrArg (fun k : Fin 64 => k.val) h
        norm_num at hv
        omega
      have hj43 : j.val < 43 := by omega
      have he : (⟨j.val, hj43⟩ : Fin 43).castAdd 21 = j := Fin.ext rfl
      rw [Function.update_of_ne hj58, ← he]
      exact (ha.work _).symm
    · have high : 7 ≤ j.val := by omega
      have hnot : j ∉ MeasuredSATCall.ports stack := by
        simpa only [MeasuredSATCall.mem_ports] using outside_stack j high
      have hj4 : j ≠ 4 := by intro h; subst j; norm_num at high
      have hj5 : j ≠ 5 := by intro h; subst j; norm_num at high
      rw [if_neg hnot, hd]
      by_cases hj58 : j = 58 <;> simp [hj4, hj5, hj58]
  · intro i
    by_cases hi : i.val < 8
    · let j : Fin 8 := ⟨i.val, hi⟩
      have he : register j = i.castAdd 8 := Fin.ext rfl
      rw [← he]
      apply CallWorkspace.reset_register
      simp
    · have high : 8 ≤ (i.castAdd 8 : Fin 32).val := Nat.le_of_not_lt hi
      have hn27 : (i.castAdd 8 : Fin 32) ≠ 27 := by
        intro h
        have he := congrArg Fin.val h
        change i.val = 27 at he
        omega
      have hn28 : (i.castAdd 8 : Fin 32) ≠ 28 := by
        intro h
        have he := congrArg Fin.val h
        change i.val = 28 at he
        omega
      have hnot : i.castAdd 8 ∉ MeasuredSATCall.ports register := by
        simpa only [MeasuredSATCall.mem_ports] using outside_register (i.castAdd 8) high
      simp only [b, CallWorkspace.resetState, RegisterResetProgram.cleared, if_neg hnot]
      rw [CallWorkspace.clearedMany_register _ _ _ _ _ hn27 hn28]
      simp only [d, RecoveryProgramStack.copyState]
      rw [StackRoutines.readRegs_frame _ 27 28 (i.castAdd 8) none hn27 hn28,
        embedState_register_frame register stack a₄ small (i.castAdd 8)
          (outside_register _ high), hprepReg _ hn27 hn28]
      exact ha.regs i
  · intro j hj hj27 hj28
    have high : 8 ≤ j.val := by omega
    have hnot : j ∉ MeasuredSATCall.ports register := by
      simpa only [MeasuredSATCall.mem_ports] using outside_register j high
    simp only [b, CallWorkspace.resetState, RegisterResetProgram.cleared, if_neg hnot]
    rw [CallWorkspace.clearedMany_register _ _ _ _ _ hj27 hj28]
    simp only [d, RecoveryProgramStack.copyState]
    rw [StackRoutines.readRegs_frame _ 27 28 j none hj27 hj28,
      embedState_register_frame register stack a₄ small j (outside_register j high)]
    exact hprepReg j hj27 hj28

theorem keep_ell (ell : ℕ) (mask : Word) :
    SqrtLog.SupportProgram.Filter.keep (ell + 1) mask.reverse =
      decide (mask.count true ≤ ell) := by
  simp only [SqrtLog.SupportProgram.Filter.keep, List.count_reverse, Nat.lt_succ_iff]

end Sudoku.CanonicalFamilyFilter
