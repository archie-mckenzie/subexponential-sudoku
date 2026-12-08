import Sudoku.CanonicalClauseData
import Sudoku.CanonicalUnaryProgram
import Sudoku.RecoveryProgramStack
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# A native validity guard for padded triples

Both comparisons use the fixed unary bit program. Their operands are copied
from runtime stacks, and all comparison fields and result bits are physically
consumed before return. The final twelve Boolean instructions recognize a
strictly increasing positive prefix followed by zeros.
-/

namespace Sudoku.CanonicalTupleGuardProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 15 40
abbrev Code := Cmd 15 40
abbrev unary (n : ℕ) : List Bool := List.replicate n true
abbrev Valid := CanonicalClauseData.Valid

def coordinate (i : Fin 3) : Fin 40 := ⟨3 + i.val, by omega⟩
def answer (i : Fin 2) : Fin 15 := ⟨3 + i.val, by omega⟩

@[simp] theorem coordinate_ne_two (i : Fin 3) : coordinate i ≠ 2 := by
  intro h; have := congrArg Fin.val h; simp [coordinate] at this <;> omega
@[simp] theorem coordinate_ne_thirty (i : Fin 3) : coordinate i ≠ 30 := by
  intro h; have := congrArg Fin.val h; simp [coordinate] at this <;> omega
@[simp] theorem coordinate_ne_thirtyOne (i : Fin 3) : coordinate i ≠ 31 := by
  intro h; have := congrArg Fin.val h; simp [coordinate] at this <;> omega
@[simp] theorem coordinate_ne_thirtyTwo (i : Fin 3) : coordinate i ≠ 32 := by
  intro h; have := congrArg Fin.val h; simp [coordinate] at this <;> omega
@[simp] theorem answer_ne_zero (i : Fin 2) : answer i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [answer] at this <;> omega
@[simp] theorem answer_ne_one (i : Fin 2) : answer i ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp [answer] at this <;> omega
@[simp] theorem answer_ne_two (i : Fin 2) : answer i ≠ 2 := by
  intro h; have := congrArg Fin.val h; simp [answer] at this <;> omega

def registerPort (i : Fin 3) : Fin 15 := Fin.castAdd 12 i
def stackPort : Fin 3 → Fin 40 := ![30, 31, 32]

theorem registerPort_injective : Function.Injective registerPort :=
  Fin.castAdd_injective 3 12
theorem stackPort_injective : Function.Injective stackPort := by decide

abbrev atom (op : StructuredProgram.Atom 15 40) : Code := .base (.atom op)

def atoms : List (StructuredProgram.Atom 15 40) → Code
  | [] => .base .skip
  | op :: ops => .seq (atom op) (atoms ops)

def executeAtoms : List (StructuredProgram.Atom 15 40) → Data → Data
  | [], d => d
  | op :: ops, d => executeAtoms ops (op.eval d)

theorem atoms_eval (ops : List (StructuredProgram.Atom 15 40)) (d : Data) :
    Eval (atoms ops) ops.length d (executeAtoms ops d) := by
  induction ops generalizing d with
  | nil => exact .base (.skip d)
  | cons op ops ih =>
    simpa only [atoms, List.length_cons, executeAtoms, Nat.add_comm] using
      (Eval.base (StructuredProgram.Eval.atom op d)).seq (ih (op.eval d))

def prepare (src dst : Fin 40) : Code :=
  .seq (RecoveryProgramStack.pushFalse dst 0)
    (RecoveryProgramStack.copy src dst 2 0 1)

def prepared (src dst : Fin 40) (d : Data) : Data :=
  RecoveryProgramStack.copyState src dst 0 1
    (RecoveryProgramStack.pushFalseState dst 0 d)

theorem prepare_eval (src dst : Fin 40) (d : Data)
    (hsd : src ≠ dst) (hs2 : src ≠ 2) (h2d : (2 : Fin 40) ≠ dst)
    (h2 : d.stacks 2 = []) :
    Eval (prepare src dst) (7 * (d.stacks src).length + 7) d (prepared src dst d) := by
  have htmp : (RecoveryProgramStack.pushFalseState dst 0 d).stacks 2 = [] := by
    simp [RecoveryProgramStack.pushFalseState, h2d, h2]
  have h := (RecoveryProgramStack.pushFalse_eval dst (0 : Fin 15) d).seq
    (RecoveryProgramStack.copy_eval src dst 2 (0 : Fin 15) 1 hsd hs2 h2d
      (by decide) _ htmp)
  simpa [prepare, prepared, RecoveryProgramStack.pushFalseState, hsd,
    show 2 + (7 * (d.stacks src).length + 5) = 7 * (d.stacks src).length + 7 by omega]
    using h

theorem prepared_stacks (src dst : Fin 40) (d : Data) (hsd : src ≠ dst) :
    (prepared src dst d).stacks =
      Function.update d.stacks dst (d.stacks src ++ false :: d.stacks dst) := by
  funext j
  by_cases hj : j = dst <;>
    simp [prepared, RecoveryProgramStack.copyState, RecoveryProgramStack.pushFalseState,
      StackRoutines.copyStacks, hj, hsd]

theorem prepared_regs (src dst : Fin 40) (d : Data) (j : Fin 15)
    (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (prepared src dst d).regs j = d.regs j := by
  simp [prepared, RecoveryProgramStack.copyState, RecoveryProgramStack.pushFalseState,
    readRegs, h0, h1]

abbrev compare : Code := .call
  (ProgramLinking.liftProgram CanonicalUnaryProgram.program registerPort stackPort)

private theorem compare_input_embedding (a b : ℕ) (d : Data)
    (h30 : d.stacks 30 = Encoding.encodeNat a)
    (h31 : d.stacks 31 = Encoding.encodeNat b) (h32 : d.stacks 32 = []) :
    embedState registerPort stackPort d
      ⟨CanonicalUnaryProgram.regs (d.regs 0) (d.regs 1) (d.regs 2),
        CanonicalUnaryProgram.stackData (Encoding.encodeNat a) (Encoding.encodeNat b) []⟩ = d := by
  apply embedState_eq registerPort stackPort registerPort_injective stackPort_injective
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [stackPort, h30, h31, h32]
  · intro i hi; rfl
  · intro i hi; rfl

/-- The concrete comparison subroutine changes only its three local stacks
and first three registers. The size of its unconsumed suffix is bounded too. -/
theorem compare_eval (a b : ℕ) (d : Data)
    (h30 : d.stacks 30 = Encoding.encodeNat a)
    (h31 : d.stacks 31 = Encoding.encodeNat b) (h32 : d.stacks 32 = []) :
    ∃ e : Data, Eval compare (CanonicalUnaryProgram.steps a b) d e ∧
      e.stacks 32 = [decide (a ≤ b)] ∧
      (e.stacks 30).length + (e.stacks 31).length ≤ a + b + 2 ∧
      (∀ j, j ≠ 30 → j ≠ 31 → j ≠ 32 → e.stacks j = d.stacks j) ∧
      (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → e.regs j = d.regs j) := by
  let localResult := StructuredProgram.State.ofCfg (CanonicalUnaryProgram.result a b [] [] [])
  have ht : Trace CanonicalUnaryProgram.program (CanonicalUnaryProgram.steps a b)
      ((⟨CanonicalUnaryProgram.regs (d.regs 0) (d.regs 1) (d.regs 2),
        CanonicalUnaryProgram.stackData (Encoding.encodeNat a) (Encoding.encodeNat b) []⟩ :
          State 3 3).withPC (some CanonicalUnaryProgram.program.entry))
      (localResult.withPC none) := by
    by_cases hab : a ≤ b <;>
      simpa [localResult, StructuredProgram.State.ofCfg, StructuredProgram.State.withPC,
        CanonicalUnaryProgram.input, CanonicalUnaryProgram.result, CanonicalUnaryProgram.data,
        CanonicalUnaryProgram.program, hab] using
        CanonicalUnaryProgram.compare_trace a b (d.regs 0) (d.regs 1) (d.regs 2) [] [] []
  have h := eval_call_lifted CanonicalUnaryProgram.program registerPort stackPort d
    registerPort_injective stackPort_injective ht
  rw [compare_input_embedding a b d h30 h31 h32] at h
  let e := embedState registerPort stackPort d localResult
  have hs (i : Fin 3) : e.stacks (stackPort i) = localResult.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  refine ⟨e, h, ?_, ?_, ?_, ?_⟩
  · have hh := hs 2
    change e.stacks 32 = _ at hh
    rw [hh]
    exact CanonicalUnaryProgram.result_output a b [] [] []
  · have hleft := hs 0
    have hright := hs 1
    change e.stacks 30 = _ at hleft
    change e.stacks 31 = _ at hright
    rw [hleft, hright]
    by_cases hab : a ≤ b <;>
      simp [localResult, StructuredProgram.State.ofCfg, CanonicalUnaryProgram.result,
        CanonicalUnaryProgram.data, CanonicalUnaryProgram.stackData, hab,
        Encoding.length_encodeNat] <;> omega
  · intro j h30j h31j h32j
    apply embedState_stack_frame
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [stackPort] at hi <;> subst j <;> contradiction
  · intro j h0 h1 h2
    apply embedState_register_frame
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [registerPort] at hi <;> subst j <;> contradiction

def clear (src : Fin 40) : Code := .call (StackRoutines.clearProgram src 0 1)
def cleared (src : Fin 40) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks src []⟩

theorem clear_eval (src : Fin 40) (d : Data) :
    Eval (clear src) (2 * (d.stacks src).length + 3) d (cleared src d) := by
  apply Eval.call
  have h := StackRoutines.clearProgram_trace src (0 : Fin 15) 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  simpa [clear, cleared, StackRoutines.clearResult, StackRoutines.clearStacks,
    StructuredProgram.State.withPC, StackRoutines.clearProgram, Nat.add_assoc] using hh

def saveAnswer (target : Fin 15) : Code :=
  atoms [.pop 32 target 1, .bnot target target]
def savedAnswer (target : Fin 15) (d : Data) : Data :=
  executeAtoms [.pop 32 target 1, .bnot target target] d

theorem saveAnswer_eval (target : Fin 15) (d : Data) :
    Eval (saveAnswer target) 2 d (savedAnswer target d) := atoms_eval _ _

theorem savedAnswer_stacks (target : Fin 15) (d : Data) :
    (savedAnswer target d).stacks = Function.update d.stacks 32 (d.stacks 32).tail := rfl

theorem savedAnswer_value (target : Fin 15) (d : Data) (bit : Bool)
    (ht1 : target ≠ 1) (hbit : d.stacks 32 = [bit]) :
    (savedAnswer target d).regs target = !bit := by
  simp [savedAnswer, executeAtoms, StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr, readRegs, ht1, hbit]

theorem savedAnswer_regs (target : Fin 15) (d : Data) (j : Fin 15)
    (hjt : j ≠ target) (hj1 : j ≠ 1) :
    (savedAnswer target d).regs j = d.regs j := by
  simp [savedAnswer, executeAtoms, StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr, readRegs, hjt, hj1]

def compareLt (left right : Fin 3) (target : Fin 2) : Code :=
  .seq (prepare (coordinate right) 30)
    (.seq (prepare (coordinate left) 31)
      (.seq compare (.seq (saveAnswer (answer target)) (.seq (clear 30) (clear 31)))))

theorem compareLt_eval (left right : Fin 3) (target : Fin 2) (a b : ℕ) (d : Data)
    (hl : d.stacks (coordinate left) = unary a)
    (hr : d.stacks (coordinate right) = unary b)
    (h2 : d.stacks 2 = []) (h30 : d.stacks 30 = [])
    (h31 : d.stacks 31 = []) (h32 : d.stacks 32 = []) :
    ∃ n ≤ 20 * (a + b + 2), ∃ e : Data,
      Eval (compareLt left right target) n d e ∧ e.stacks = d.stacks ∧
      e.regs (answer target) = decide (a < b) ∧
      (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ answer target → e.regs j = d.regs j) := by
  let d1 := prepared (coordinate right) 30 d
  let d2 := prepared (coordinate left) 31 d1
  have hd1 := prepared_stacks (coordinate right) 30 d (coordinate_ne_thirty right)
  have hd2 := prepared_stacks (coordinate left) 31 d1 (coordinate_ne_thirtyOne left)
  have h2d1 : d1.stacks 2 = [] := by simp [d1, hd1, h2]
  have hleftd1 : d1.stacks (coordinate left) = unary a := by
    simp [d1, hd1, hl]
  have ha : d2.stacks 30 = Encoding.encodeNat b := by
    simp [d2, hd2, d1, hd1, hr, h30, Encoding.encodeNat]
  have hb : d2.stacks 31 = Encoding.encodeNat a := by
    simp [d2, hd2, d1, hd1, hl, h31, Encoding.encodeNat]
  have hz : d2.stacks 32 = [] := by simp [d2, hd2, d1, hd1, h32]
  obtain ⟨mid, hcmp, hout, hlen, hsf, hrf⟩ := compare_eval b a d2 ha hb hz
  let saved := savedAnswer (answer target) mid
  let firstClear := cleared 30 saved
  let final := cleared 31 firstClear
  have hsave := saveAnswer_eval (answer target) mid
  have hclear30 := clear_eval 30 saved
  have hclear31 := clear_eval 31 firstClear
  have hfinalStacks : final.stacks = d.stacks := by
    funext j
    by_cases hj30 : j = 30
    · subst j; simp [final, firstClear, cleared, h30]
    by_cases hj31 : j = 31
    · subst j; simp [final, cleared, h31]
    by_cases hj32 : j = 32
    · subst j
      simp [final, firstClear, cleared, saved, savedAnswer_stacks, hout, h32]
    · simp only [final, firstClear, cleared, Function.update_of_ne hj30,
        Function.update_of_ne hj31, saved, savedAnswer_stacks,
        Function.update_of_ne hj32]
      rw [hsf j hj30 hj31 hj32]
      simp [d2, hd2, d1, hd1, hj30, hj31]
  have hfinalValue : final.regs (answer target) = decide (a < b) := by
    have hs := savedAnswer_value (answer target) mid (decide (b ≤ a))
      (answer_ne_one target) hout
    have hn : (!decide (b ≤ a)) = decide (a < b) := by
      by_cases h : b ≤ a
      · have hh : ¬a < b := by omega
        simp [h, hh]
      · have hh : a < b := by omega
        simp [h, hh]
    rw [hn] at hs
    simpa [final, firstClear, cleared, readRegs, saved] using hs
  have hfinalFrame (j : Fin 15) (hj0 : j ≠ 0) (hj1 : j ≠ 1)
      (hj2 : j ≠ 2) (hjt : j ≠ answer target) : final.regs j = d.regs j := by
    simp only [final, firstClear, cleared, readRegs, Function.update_of_ne hj0,
      Function.update_of_ne hj1]
    rw [show saved.regs j = mid.regs j from savedAnswer_regs _ _ _ hjt hj1,
      hrf j hj0 hj1 hj2]
    exact (prepared_regs (coordinate left) 31 d1 j hj0 hj1).trans
      (prepared_regs (coordinate right) 30 d j hj0 hj1)
  have hp1 := prepare_eval (coordinate right) 30 d (coordinate_ne_thirty right)
    (coordinate_ne_two right) (by decide) h2
  have hp2 := prepare_eval (coordinate left) 31 d1 (coordinate_ne_thirtyOne left)
    (coordinate_ne_two left) (by decide) h2d1
  have htime1 : (d.stacks (coordinate right)).length = b := by simp [hr]
  have htime2 : (d1.stacks (coordinate left)).length = a := by simp [hleftd1]
  rw [htime1] at hp1
  rw [htime2] at hp2
  have hrun := hp1.seq (hp2.seq (hcmp.seq (hsave.seq (hclear30.seq hclear31))))
  refine ⟨(7 * b + 7) + ((7 * a + 7) + (CanonicalUnaryProgram.steps b a +
    (2 + ((2 * (saved.stacks 30).length + 3) +
      (2 * (firstClear.stacks 31).length + 3))))), ?_, final, hrun,
    hfinalStacks, hfinalValue, hfinalFrame⟩
  have hsteps := CanonicalUnaryProgram.steps_le b a
  have hmin := Nat.min_le_left b a
  have h30len : (saved.stacks 30).length = (mid.stacks 30).length := by
    simp [saved, savedAnswer_stacks]
  have h31len : (firstClear.stacks 31).length = (mid.stacks 31).length := by
    simp [firstClear, cleared, saved, savedAnswer_stacks]
  rw [h30len, h31len]
  omega

def finishOps : List (StructuredProgram.Atom 15 40) :=
  [.peek 3 0 5, .peek 4 0 6, .peek 5 0 7,
   .bnot 8 6, .bnot 9 7,
   .bor 10 8 5, .bor 11 9 6, .bor 12 8 3, .bor 13 9 4,
   .band 10 10 11, .band 12 12 13, .band 14 10 12]

def finish : Code := atoms finishOps
def finished (d : Data) : Data := executeAtoms finishOps d

theorem finish_eval (d : Data) : Eval finish 12 d (finished d) := atoms_eval _ _
theorem finished_stacks (d : Data) : (finished d).stacks = d.stacks := rfl

@[simp] theorem unary_head_present (n : ℕ) : (unary n).head?.isSome = decide (0 < n) := by
  cases n <;> simp [unary]

@[simp] theorem not_positive (n : ℕ) : (!decide (0 < n)) = decide (n = 0) := by
  cases n <;> simp

theorem finished_value (a b c : ℕ) (d : Data)
    (ha : d.stacks 3 = unary a) (hb : d.stacks 4 = unary b)
    (hc : d.stacks 5 = unary c)
    (hab : d.regs 3 = decide (a < b)) (hbc : d.regs 4 = decide (b < c)) :
    (finished d).regs 14 = decide (Valid a b c) := by
  apply Bool.eq_iff_iff.mpr
  simp [finished, finishOps, executeAtoms, StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr, readRegs,
    ha, hb, hc, hab, hbc, Valid, CanonicalClauseData.Valid,
    Bool.decide_and, Bool.decide_or, not_positive, Bool.and_assoc, and_assoc]
  exact (decide_eq_true_iff).symm

def guard : Code := .seq (compareLt 0 1 0) (.seq (compareLt 1 2 1) finish)

/-- A fixed guard executes on the three runtime unary counters. All stacks
are restored, including the copied comparison fields and temporary stack. -/
theorem guard_eval (a b c : ℕ) (d : Data)
    (ha : d.stacks 3 = unary a) (hb : d.stacks 4 = unary b)
    (hc : d.stacks 5 = unary c)
    (h2 : d.stacks 2 = []) (h30 : d.stacks 30 = [])
    (h31 : d.stacks 31 = []) (h32 : d.stacks 32 = []) :
    ∃ n ≤ 100 * (a + b + c + 1), ∃ e : Data,
      Eval guard n d e ∧ e.stacks = d.stacks ∧
      e.regs 14 = decide (Valid a b c) := by
  obtain ⟨n, hn, first, hfirst, hfirstStacks, hfirstValue, hfirstFrame⟩ :=
    compareLt_eval 0 1 0 a b d ha hb h2 h30 h31 h32
  obtain ⟨m, hm, second, hsecond, hsecondStacks, hsecondValue, hsecondFrame⟩ :=
    compareLt_eval 1 2 1 b c first (by simpa [hfirstStacks, coordinate] using hb)
      (by simpa [hfirstStacks, coordinate] using hc) (by simpa [hfirstStacks] using h2)
      (by simpa [hfirstStacks] using h30) (by simpa [hfirstStacks] using h31)
      (by simpa [hfirstStacks] using h32)
  have hstack : second.stacks = d.stacks := hsecondStacks.trans hfirstStacks
  have hreg3 : second.regs 3 = decide (a < b) :=
    (hsecondFrame 3 (by decide) (by decide) (by decide) (by decide)).trans hfirstValue
  refine ⟨n + (m + 12), by omega, finished second,
    hfirst.seq (hsecond.seq (finish_eval second)),
    (finished_stacks second).trans hstack, ?_⟩
  exact finished_value a b c second (by simpa [hstack] using ha)
    (by simpa [hstack] using hb) (by simpa [hstack] using hc) hreg3 hsecondValue

end Sudoku.CanonicalTupleGuardProgram
