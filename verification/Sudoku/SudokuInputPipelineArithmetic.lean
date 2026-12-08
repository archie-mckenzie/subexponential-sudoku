import Sudoku.SudokuInputPipelineProgram

/-! Native, framed execution of the pipeline's fixed coordinate-packing calls.
The tag-code theorem also covers the fixed universe-width tag 4. -/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SubexpIndexWidthProgram (unary)

private theorem state_ext {a b : Data} (hr : a.regs = b.regs)
    (hs : a.stacks = b.stacks) : a = b := by
  cases a
  cases b
  cases hr
  cases hs
  rfl

def pushed (port : Fin 40) (bit : Bool) (d : Data) : Data :=
  ⟨Function.update d.regs 0 bit, Function.update d.stacks port (bit :: d.stacks port)⟩

theorem push_eval (port : Fin 40) (bit : Bool) (d : Data) :
    Eval (push port bit) 2 d (pushed port bit d) := by
  have h := (Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 8) bit) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (.push port 0) _))
  simpa [push, atom, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    execInstr, StructuredProgram.State.ofCfg, StructuredProgram.State.withPC] using h

/-- Fixed tag words are physically pushed, at two instructions per token. -/
theorem tagCode_eval (port : Fin 40) (tag : ℕ) (d : Data) :
    ∃ e, Eval (tagCode port tag) (2 * tag) d e ∧
      e.stacks = Function.update d.stacks port (unary tag ++ d.stacks port) ∧
      ∀ j : Fin 8, j ≠ 0 → e.regs j = d.regs j := by
  induction tag generalizing d with
  | zero =>
      refine ⟨d, .base (.skip d), ?_, fun _ _ => rfl⟩
      simp [unary]
  | succ tag ih =>
      obtain ⟨e, he, hs, hr⟩ := ih (pushed port true d)
      refine ⟨e, ?_, ?_, ?_⟩
      · have h := (push_eval port true d).seq he
        simpa [tagCode, Nat.mul_add, Nat.add_comm, Nat.add_left_comm] using h
      · rw [hs]
        funext j
        by_cases hj : j = port
        · subst j
          simp [pushed, unary, List.replicate_add, List.append_assoc]
        · simp [pushed, hj]
      · intro j hj
        exact (hr j hj).trans (by simp [pushed, hj])

private theorem reg3_injective : Function.Injective reg3 := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

private def packState (target : Fin 40) (digits : Fin 4 → Fin 40) (d : Data) :
    SudokuScopeArithmeticProgram.Data :=
  ⟨fun r => d.regs (reg3 r), fun s => d.stacks (arithmeticPorts target digits s)⟩

private theorem embed_packState (target : Fin 40) (digits : Fin 4 → Fin 40)
    (hinj : Function.Injective (arithmeticPorts target digits)) (d : Data) :
    embedState reg3 (arithmeticPorts target digits) d (packState target digits d) = d := by
  apply state_ext
  · funext j
    by_cases hj : ∃ i, reg3 i = j
    · obtain ⟨i, rfl⟩ := hj
      exact embedState_register reg3 (arithmeticPorts target digits) d
        (packState target digits d) reg3_injective i
    · exact embedState_register_frame reg3 (arithmeticPorts target digits) d
        (packState target digits d) j hj
  · funext j
    by_cases hj : ∃ i, arithmeticPorts target digits i = j
    · obtain ⟨i, rfl⟩ := hj
      exact embedState_stack reg3 (arithmeticPorts target digits) d
        (packState target digits d) hinj i
    · exact embedState_stack_frame reg3 (arithmeticPorts target digits) d
        (packState target digits d) j hj

/-- A packing call changes only its designated output stack. All loop control
registers outside the arithmetic routine's three assigned registers survive.
Every tag push and the lifted subroutine return is charged. -/
theorem pack_eval (target : Fin 40) (tag b : ℕ) (digits : Fin 4 → Fin 40)
    (values : Fin 4 → ℕ) (d : Data)
    (hinj : Function.Injective (arithmeticPorts target digits))
    (htarget : d.stacks target = []) (hb : d.stacks 0 = unary b)
    (h34 : d.stacks 34 = []) (h35 : d.stacks 35 = []) (h36 : d.stacks 36 = [])
    (hvalues : ∀ i, d.stacks (digits i) = unary (values i)) :
    ∃ t e, Eval (pack target tag digits) t d e ∧
      e.stacks = Function.update d.stacks target
        (unary (InputIndices.pack4 b tag (values 0) (values 1) (values 2) (values 3))) ∧
      (∀ j : Fin 8, j ≠ 0 → j ≠ 1 → j ≠ 2 → e.regs j = d.regs j) ∧
      t ≤ 2 * tag + SudokuScopeArithmeticProgram.cost b tag
        (values 0) (values 1) (values 2) (values 3) + 1 := by
  obtain ⟨a, ha, hsa, hra⟩ := tagCode_eval target tag d
  have hport (i : Fin 9) (hi : i ≠ 0) : arithmeticPorts target digits i ≠ target := by
    intro h
    apply hi
    apply hinj
    exact h
  have hread (i : Fin 9) (hi : i ≠ 0) :
      (packState target digits a).stacks i = d.stacks (arithmeticPorts target digits i) := by
    change a.stacks (arithmeticPorts target digits i) = _
    rw [hsa]
    simp [hport i hi]
  have hprefix : (packState target digits a).stacks 0 = unary tag := by
    simp [packState, arithmeticPorts, hsa, htarget]
  obtain ⟨t, e, he, hse, ht⟩ := SudokuScopeArithmeticProgram.command_eval b tag
    (values 0) (values 1) (values 2) (values 3) (packState target digits a)
    hprefix ((hread 1 (by decide)).trans hb)
    ((hread 2 (by decide)).trans h34) ((hread 3 (by decide)).trans h35)
    ((hread 4 (by decide)).trans h36) ((hread 5 (by decide)).trans (hvalues 0))
    ((hread 6 (by decide)).trans (hvalues 1)) ((hread 7 (by decide)).trans (hvalues 2))
    ((hread 8 (by decide)).trans (hvalues 3))
  have hcall := eval_call_lifted SudokuScopeArithmeticProgram.program reg3
    (arithmeticPorts target digits) a reg3_injective hinj (compiled_halt_trace he 0 0)
  rw [embed_packState target digits hinj a] at hcall
  refine ⟨2 * tag + (t + 1), embedState reg3 (arithmeticPorts target digits) a e,
    ha.seq hcall, ?_, ?_, by omega⟩
  · funext j
    by_cases hj : ∃ i, arithmeticPorts target digits i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [embedState_stack reg3 (arithmeticPorts target digits) a e hinj i, hse]
      by_cases hi : i = 0
      · subst i
        simp [arithmeticPorts]
      · simp only [Function.update_noteq hi]
        rw [hread i hi]
        simp [hport i hi]
    · rw [embedState_stack_frame reg3 (arithmeticPorts target digits) a e j hj, hsa]
      have hne : j ≠ target := by
        intro h
        apply hj
        exact ⟨0, by simpa [arithmeticPorts] using h.symm⟩
      simp [hne]
  · intro j hj0 hj1 hj2
    have hj : ¬ ∃ i, reg3 i = j := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [reg3] at hi <;> subst j <;> contradiction
    rw [embedState_register_frame reg3 (arithmeticPorts target digits) a e j hj]
    exact hra j hj0

end Sudoku.SudokuInputPipelineProgram
