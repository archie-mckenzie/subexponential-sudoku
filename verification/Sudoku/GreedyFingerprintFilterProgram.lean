import Sudoku.GreedyAllFingerprintsProgram
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-!
Measured fixed-port fingerprint cardinality filtering. The copied masks and
unary threshold are physically consumed by the predicate and its cleanup.
The source record and all persistent masters are preserved.
-/

namespace Sudoku.GreedyFingerprintFilterProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyAllFingerprintsProgram

abbrev Data := GreedyRoundProgram.Data
abbrev Code := GreedyRoundProgram.Code
abbrev ports := Native.ports

abbrev prefixCommand : Code := .seq (copyFingerprint ports)
  (.seq (copyThreshold ports) (.seq (retainCall ports) (clearTest ports)))

abbrev reg : Fin 4 → Fin 20 := GreedyRoundProgram.registers (by decide)
abbrev stk : Fin 3 → Fin 64 := ![0, 1, 2]

theorem reg_injective : Function.Injective reg :=
  GreedyRoundProgram.registers_injective (by decide)

theorem stk_injective : Function.Injective stk := by decide

def copied (a : Data) : Data :=
  afterCopy (afterCopy a 52 0 0 1) 46 2 0 1

/-- This state is the result of two real erasing programs. -/
def cleaned (a : Data) : Data :=
  CallWorkspace.clearedOne 2 0 1 (CallWorkspace.clearedOne 1 0 1 a)

theorem clear_eval (a : Data) :
    Eval (clearTest ports)
      (2 * (a.stacks 1).length + 3 + (2 * (a.stacks 2).length + 3)) a (cleaned a) := by
  have h₁ := CallWorkspace.clearOne_eval (1 : Fin 64) (0 : Fin 20) 1 a
  have h₂ := CallWorkspace.clearOne_eval (2 : Fin 64) (0 : Fin 20) 1
    (CallWorkspace.clearedOne 1 0 1 a)
  have hlength : (CallWorkspace.clearedOne 1 0 1 a).stacks 2 = a.stacks 2 := by
    simp [CallWorkspace.clearedOne, StackRoutines.clearStacks]
  rw [hlength] at h₂
  exact h₁.seq h₂

theorem cleaned_flag (a : Data) : (cleaned a).regs 3 = a.regs 3 := by
  simp [cleaned, CallWorkspace.clearedOne, readRegs]

theorem cleaned_control (a : Data) (j : Fin 20) (hj : 4 ≤ j.val) :
    (cleaned a).regs j = a.regs j := by
  have h0 : j ≠ 0 := by intro h; subst j; omega
  have h1 : j ≠ 1 := by intro h; subst j; omega
  simp [cleaned, CallWorkspace.clearedOne, readRegs, h0, h1]

theorem cleaned_stack (a : Data) (j : Fin 64) :
    (cleaned a).stacks j = if j = 1 ∨ j = 2 then [] else a.stacks j := by
  by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;>
    simp [cleaned, CallWorkspace.clearedOne, StackRoutines.clearStacks, h1, h2]

structure Result (a b : Data) : Prop where
  flag : b.regs 3 = decide ((a.stacks 52).count true < (a.stacks 46).length)
  empty0 : b.stacks 0 = []
  empty1 : b.stacks 1 = []
  empty2 : b.stacks 2 = []
  frame : ∀ j : Fin 64, j ≠ 0 → j ≠ 1 → j ≠ 2 → b.stacks j = a.stacks j
  control : ∀ j : Fin 20, 4 ≤ j.val → b.regs j = a.regs j

/-- Both copies, the complete predicate call, and erasure of both comparison
residues are included. The bound is independent of the contents of the
fingerprint and of which solution-recovery query supplied the ground mask. -/
theorem prefix_eval (a : Data)
    (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = []) (h2 : a.stacks 2 = [])
    (ht : a.stacks 62 = []) :
    ∃ n b, n ≤ 17 * (a.stacks 52).length + 9 * (a.stacks 46).length + 27 ∧
      Eval prefixCommand n a b ∧ Result a b := by
  let a₁ := afterCopy a 52 0 0 1
  let a₂ := copied a
  have hc₁ : Eval (copyFingerprint ports) (7 * (a.stacks 52).length + 5) a a₁ :=
    GreedyRoundProgram.copy_eval 52 0 a (by decide) (by decide) (by decide) ht
  have ht₁ : a₁.stacks 62 = [] := by
    simpa [a₁, afterCopy, StackRoutines.copyStacks] using ht
  have hc₂ := GreedyRoundProgram.copy_eval 46 2 a₁
    (by decide) (by decide) (by decide) ht₁
  have hell₁ : a₁.stacks 46 = a.stacks 46 := by
    simp [a₁, afterCopy, StackRoutines.copyStacks]
  rw [hell₁] at hc₂
  have hproject : projectState reg stk a₂ =
      Retain.data (a₂.regs ∘ reg) (a.stacks 52) [] (a.stacks 46) := by
    apply state_ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [projectState, Retain.data, a₂, copied, afterCopy,
          StackRoutines.copyStacks, stk, h0, h1, h2]
  obtain ⟨n, hn, small, hr, hf, hs0, hs1, hs2⟩ :=
    Retain.retain_trace (a₂.regs ∘ reg) (a.stacks 52) (a.stacks 46)
  rw [← hproject] at hr
  have hretain := eval_call_from_state Retain.program reg stk a₂
    reg_injective stk_injective hr
  let c := embedState reg stk a₂ small
  have hclear := clear_eval c
  have hc1 : c.stacks 1 = small.stacks 1 :=
    embedState_stack reg stk a₂ small stk_injective 1
  have hc2 : c.stacks 2 = small.stacks 2 :=
    embedState_stack reg stk a₂ small stk_injective 2
  have hcf : c.regs 3 = small.regs 3 :=
    embedState_register reg stk a₂ small reg_injective 3
  have hc0 : c.stacks 0 = [] :=
    (embedState_stack reg stk a₂ small stk_injective 0).trans hs0
  have hcount : (a.stacks 52).count true ≤ (a.stacks 52).length := List.count_le_length
  refine ⟨_, cleaned c, ?_, hc₁.seq (hc₂.seq (hretain.seq hclear)), ?_⟩
  · rw [hc1, hc2]
    omega
  · refine ⟨(cleaned_flag c).trans (hcf.trans hf), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [cleaned_stack] using hc0
    · simp [cleaned_stack]
    · simp [cleaned_stack]
    · intro j hj0 hj1 hj2
      rw [cleaned_stack, if_neg (by simp [hj1, hj2])]
      have hout : ¬ ∃ i, stk i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hj0 hi.symm
        · exact hj1 hi.symm
        · exact hj2 hi.symm
      rw [show c = embedState reg stk a₂ small from rfl,
        embedState_stack_frame reg stk a₂ small j hout]
      simp [a₂, copied, afterCopy, StackRoutines.copyStacks, hj0, hj2]
    · intro j hj
      rw [cleaned_control c j hj]
      have hout : ¬ ∃ i, reg i = j := by
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        have hi' := i.isLt
        change i.val = j.val at hv
        omega
      rw [show c = embedState reg stk a₂ small from rfl,
        embedState_register_frame reg stk a₂ small j hout]
      have hj0 : j ≠ 0 := by intro h; subst j; omega
      have hj1 : j ≠ 1 := by intro h; subst j; omega
      simp [a₂, copied, afterCopy, readRegs, hj0, hj1]

/-- The strict cardinality test agrees with the semantic fingerprint filter
on the dense incidence representation used by the concrete parser. -/
theorem prefix_mask_eval {m : ℕ} (fingerprint : Finset (Fin m)) (ell : ℕ) (a : Data)
    (hrow : a.stacks 52 = PreprocessingBits.mask id fingerprint)
    (hell : (a.stacks 46).length = ell)
    (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = []) (h2 : a.stacks 2 = [])
    (ht : a.stacks 62 = []) :
    ∃ n b, n ≤ 17 * m + 9 * ell + 27 ∧ Eval prefixCommand n a b ∧
      Result a b ∧ b.regs 3 = decide (fingerprint.card < ell) := by
  obtain ⟨n, b, hn, he, hb⟩ := prefix_eval a h0 h1 h2 ht
  refine ⟨n, b, ?_, he, hb, ?_⟩
  · simpa only [hrow, PreprocessingBits.mask_length, hell] using hn
  · simpa only [hrow, mask_count_true, hell] using hb.flag

/-- Dropped records are erased one bit at a time. This does not allocate an
output row and leaves every other stack untouched. -/
theorem discard_eval (a : Data) :
    Eval (discard ports) (2 * (a.stacks 52).length + 3)
      a (CallWorkspace.clearedOne 52 0 1 a) :=
  CallWorkspace.clearOne_eval 52 0 1 a

def restored (a : Data) : Data :=
  ⟨Function.update (Function.update (Function.update a.regs 16 false) 17 true) 15 false,
    a.stacks⟩

/-- The parser flag resets are actual Boolean instructions, including their
three transitions in the callback budget. -/
theorem restore_eval (a : Data) : Eval (restoreFlags ports) 3 a (restored a) := by
  have h₁ := Eval.base (StructuredProgram.Eval.atom (.set (16 : Fin 20) false) a)
  have h₂ := Eval.base (StructuredProgram.Eval.atom (.set (17 : Fin 20) true)
    ((StructuredProgram.Atom.set (16 : Fin 20) false).eval a))
  have h₃ := Eval.base (StructuredProgram.Eval.atom (.set (15 : Fin 20) false)
    ((StructuredProgram.Atom.set (17 : Fin 20) true).eval
      ((StructuredProgram.Atom.set (16 : Fin 20) false).eval a)))
  exact h₁.seq (h₂.seq h₃)

theorem restored_flags (a : Data) :
    (restored a).regs 16 = false ∧ (restored a).regs 17 = true ∧
      (restored a).regs 15 = false := by
  simp [restored]

theorem restored_stack (a : Data) (j : Fin 64) : (restored a).stacks j = a.stacks j := rfl

theorem restored_register (a : Data) (j : Fin 20)
    (h15 : j ≠ 15) (h16 : j ≠ 16) (h17 : j ≠ 17) :
    (restored a).regs j = a.regs j := by
  simp [restored, h15, h16, h17]

/-- The complete rejected-fingerprint branch includes physical payload
erasure and restores the parser flags needed for the next framed row. -/
theorem discard_restore_eval (a : Data) :
    Eval (.seq (discard ports) (restoreFlags ports))
      (2 * (a.stacks 52).length + 6) a
      (restored (CallWorkspace.clearedOne 52 0 1 a)) := by
  have h := (discard_eval a).seq (restore_eval (CallWorkspace.clearedOne 52 0 1 a))
  simpa only [Nat.add_assoc] using h

/-- Join the already measured filter prefix to the callback's actual branch
and flag-restoration tail without changing the fixed command syntax. -/
theorem append_prefix {n k : ℕ} {a b c : Data} (selectedDriver : Code)
    (hp : Eval prefixCommand n a b)
    (ht : Eval (.seq (.ite 3 selectedDriver (discard ports)) (restoreFlags ports)) k b c) :
    Eval (callback ports selectedDriver) (n + k) a c := by
  cases hp with
  | @seq _ _ n₁ nrest _ mid _ h₁ hrest =>
    cases hrest with
    | @seq _ _ n₂ nrest₂ _ mid₂ _ h₂ hrest₂ =>
      cases hrest₂ with
      | @seq _ _ n₃ n₄ _ mid₃ _ h₃ h₄ =>
        simpa [callback, ports, Native.ports, GreedyRoundProgram.registers, Nat.add_assoc] using
          h₁.seq (h₂.seq (h₃.seq (h₄.seq ht)))

/-- Complete execution for a rejected fingerprint. No execution hypothesis
on `selectedDriver` is needed, because this actual branch is not entered. -/
theorem rejected_callback_eval (selectedDriver : Code) (a : Data)
    (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = []) (h2 : a.stacks 2 = [])
    (ht : a.stacks 62 = [])
    (hreject : (a.stacks 46).length ≤ (a.stacks 52).count true) :
    ∃ n b, n ≤ 19 * (a.stacks 52).length + 9 * (a.stacks 46).length + 34 ∧
      Eval (callback ports selectedDriver) n a b ∧
      b.stacks 52 = [] ∧ b.regs 16 = false ∧ b.regs 17 = true ∧ b.regs 15 = false ∧
      (∀ j : Fin 64, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 52 → b.stacks j = a.stacks j) ∧
      b.stacks 0 = [] ∧ b.stacks 1 = [] ∧ b.stacks 2 = [] := by
  obtain ⟨n, c, hn, he, hc⟩ := prefix_eval a h0 h1 h2 ht
  have hfalse : c.regs 3 = false := by
    rw [hc.flag]
    simp [Nat.not_lt.mpr hreject]
  have hrow : c.stacks 52 = a.stacks 52 := hc.frame 52 (by decide) (by decide) (by decide)
  let d := CallWorkspace.clearedOne 52 0 1 c
  have hd := discard_eval c
  have hb := (Eval.ite_false (yes := selectedDriver) hfalse hd).seq (restore_eval d)
  have hall := append_prefix selectedDriver he hb
  refine ⟨_, restored d, ?_, hall, ?_, (restored_flags d).1,
    (restored_flags d).2.1, (restored_flags d).2.2, ?_, ?_, ?_, ?_⟩
  · rw [hrow]
    omega
  · simp [restored, d, CallWorkspace.clearedOne, StackRoutines.clearStacks]
  · intro j hj0 hj1 hj2 hj52
    simpa [restored, d, CallWorkspace.clearedOne, StackRoutines.clearStacks, hj52] using
      hc.frame j hj0 hj1 hj2
  · simpa [restored, d, CallWorkspace.clearedOne, StackRoutines.clearStacks] using hc.empty0
  · simpa [restored, d, CallWorkspace.clearedOne, StackRoutines.clearStacks] using hc.empty1
  · simpa [restored, d, CallWorkspace.clearedOne, StackRoutines.clearStacks] using hc.empty2

end Sudoku.GreedyFingerprintFilterProgram
