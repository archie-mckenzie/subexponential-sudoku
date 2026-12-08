import Sudoku.SmallCoverDPInitializeProgram

/-!
# Initial-table construction in the fixed cover-query store

The mask stream and sentinel are retained on stacks25 and33. A physical copy
feeds the initializer; the resulting association table replaces empty stack14.
The remaining caller store is framed by the finite-program relocation proof.
-/

namespace Sudoku.SmallCoverDPInitializeLift

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 20 35
abbrev Code := Cmd 20 35

def reg : Fin 8 → Fin 20 := Fin.castAdd 12
def stk : Fin 6 → Fin 35 := ![9, 10, 14, 11, 12, 33]

theorem reg_injective : Function.Injective reg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 20 => k.val) h

theorem stk_injective : Function.Injective stk := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [stk]

def callInitialize : Code := .call
  (ProgramLinking.liftProgram SmallCoverDPInitializeProgram.program reg stk)
def copyInput : Code := .call (StackRoutines.copyProgram 25 9 30 0 1)
def command : Code := .seq copyInput callInitialize
def program := compiled command 25 14

def table (sentinel : List Bool) (masks : List (List Bool)) : List Bool :=
  Subexp.SelectorProgram.rawRecords
    (masks.reverse.map (fun mask => (mask, SmallCoverDPInitializeProgram.initial sentinel mask)))

private theorem extend_restrict {α β γ : Type*} (f : α → β)
    (hf : Function.Injective f) (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem embed_restrict (d : Data) :
    embedState reg stk d ⟨d.regs ∘ reg, d.stacks ∘ stk⟩ = d := by
  unfold embedState
  rw [extend_restrict _ reg_injective, extend_restrict _ stk_injective]

private theorem high_not_reg (i : Fin 20) (hi : 8 ≤ i.val) :
    ¬ ∃ j, reg j = i := by
  rintro ⟨j, hj⟩
  have hval := congrArg Fin.val hj
  have hjlt := j.isLt
  simp [reg] at hval
  omega

/-- The relocated initializer consumes only its source and changes only its
output; the prescribed work stacks begin and end empty. -/
theorem callInitialize_eval (d : Data) (sentinel : List Bool) (masks : List (List Bool))
    (W : ℕ) (hwidth : ∀ mask ∈ masks, mask.length ≤ W)
    (h9 : d.stacks 9 = Encoding.encodeList id masks)
    (h10 : d.stacks 10 = []) (h11 : d.stacks 11 = [])
    (h12 : d.stacks 12 = []) (h14 : d.stacks 14 = [])
    (h33 : d.stacks 33 = sentinel) :
    ∃ n ≤ 4 + masks.length * (25 * W + 15 * sentinel.length + 46), ∃ e : Data,
      Eval callInitialize n d e ∧
      e.stacks = Function.update (Function.update d.stacks 9 []) 14 (table sentinel masks) ∧
      (∀ i : Fin 20, 8 ≤ i.val → e.regs i = d.regs i) := by
  let a : SmallCoverDPInitializeProgram.Data := ⟨d.regs ∘ reg, d.stacks ∘ stk⟩
  have hquiet : SmallCoverDPInitializeProgram.Quiet sentinel a := by
    simp [SmallCoverDPInitializeProgram.Quiet, a, stk, h10, h11, h12, h33]
  obtain ⟨next, hq, hout, n, hn, ht⟩ := SmallCoverDPInitializeProgram.program_runs
    sentinel masks W hwidth a hquiet (a.regs 5) (a.regs 6) (a.regs 7)
  have hstart : RecordPrograms.state SmallCoverDPInitializeProgram.ports a
      (a.regs 5) (a.regs 6) (a.regs 7) (Encoding.encodeList id masks) [] = a := by
    apply RecordPrograms.state_eq_self <;> simp [SmallCoverDPInitializeProgram.ports, a, stk, h9, h12]
  rw [hstart] at ht
  let b := RecordPrograms.state SmallCoverDPInitializeProgram.ports next false true false [] []
  have he := eval_call_lifted SmallCoverDPInitializeProgram.program reg stk d
    reg_injective stk_injective (a := a) (b := b) ht
  change Eval callInitialize n (embedState reg stk d a) (embedState reg stk d b) at he
  have ha : embedState reg stk d a = d := embed_restrict d
  rw [ha] at he
  have hb0 : b.stacks 0 = [] := by
    simp [b, SmallCoverDPInitializeProgram.ports, RecordPrograms.state]
  have hb1 : b.stacks 1 = [] := by
    simpa [b, SmallCoverDPInitializeProgram.ports, RecordPrograms.state] using hq.1
  have hb2 : b.stacks 2 = table sentinel masks := by
    simpa [b, SmallCoverDPInitializeProgram.ports, RecordPrograms.state,
      a, stk, table, h14] using hout
  have hb3 : b.stacks 3 = [] := by
    simpa [b, SmallCoverDPInitializeProgram.ports, RecordPrograms.state] using hq.2.1
  have hb4 : b.stacks 4 = [] := by
    simp [b, SmallCoverDPInitializeProgram.ports, RecordPrograms.state]
  have hb5 : b.stacks 5 = sentinel := by
    simpa [b, SmallCoverDPInitializeProgram.ports, RecordPrograms.state] using hq.2.2.2
  refine ⟨n, hn, embedState reg stk d b, he, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, stk j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ stk_injective]
      fin_cases j <;> simp [stk, hb0, hb1, hb2, hb3, hb4, hb5, h10, h11, h12, h33]
    · rw [embedState_stack_frame _ _ _ _ i hi]
      have h9i : i ≠ 9 := by intro h; exact hi ⟨0, by simpa [stk] using h.symm⟩
      have h14i : i ≠ 14 := by intro h; exact hi ⟨2, by simpa [stk] using h.symm⟩
      simp [h9i, h14i]
  · intro i hi
    exact embedState_register_frame _ _ _ _ i (high_not_reg i hi)

def copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 25 9 d.stacks⟩

theorem copyInput_eval (d : Data) (h9 : d.stacks 9 = []) (h30 : d.stacks 30 = []) :
    Eval copyInput (7 * (d.stacks 25).length + 5) d (copied d) ∧
    (copied d).stacks = Function.update d.stacks 9 (d.stacks 25) ∧
    (∀ i : Fin 20, 8 ≤ i.val → (copied d).regs i = d.regs i) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Eval.call
    exact ListRegisterProgram.copy_run (25 : Fin 35) 9 30 (0 : Fin 20) 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h30
  · funext i
    simp [copied, StackRoutines.copyStacks, h9]
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    simp [copied, readRegs, h0, h1]

/-- The complete prepared-table stage preserves G and B and restores its
temporary source, so every later cover query can reuse the same data. -/
theorem command_eval (d : Data) (sentinel : List Bool) (masks : List (List Bool))
    (W : ℕ) (hwidth : ∀ mask ∈ masks, mask.length ≤ W)
    (h9 : d.stacks 9 = []) (h10 : d.stacks 10 = [])
    (h11 : d.stacks 11 = []) (h12 : d.stacks 12 = [])
    (h14 : d.stacks 14 = []) (h30 : d.stacks 30 = [])
    (h25 : d.stacks 25 = Encoding.encodeList id masks) (h33 : d.stacks 33 = sentinel) :
    ∃ n ≤ 7 * (Encoding.encodeList id masks).length + 9 +
        masks.length * (25 * W + 15 * sentinel.length + 46), ∃ e : Data,
      Eval command n d e ∧
      e.stacks = Function.update d.stacks 14 (table sentinel masks) ∧
      (∀ i : Fin 20, 8 ≤ i.val → e.regs i = d.regs i) := by
  obtain ⟨hc, hcs, hcr⟩ := copyInput_eval d h9 h30
  obtain ⟨n, hn, e, he, hes, her⟩ := callInitialize_eval (copied d) sentinel masks W hwidth
    (by simp [hcs, h25]) (by simp [hcs, h10]) (by simp [hcs, h11])
    (by simp [hcs, h12]) (by simp [hcs, h14]) (by simp [hcs, h33])
  refine ⟨(7 * (d.stacks 25).length + 5) + n, ?_, e, hc.seq he, ?_, ?_⟩
  · rw [h25]
    omega
  · rw [hes, hcs]
    funext i
    by_cases hi : i = 9
    · simp [hi, h9]
    · by_cases ho : i = 14
      · simp [ho]
      · simp [Function.update_apply, hi, ho]
  · exact fun i hi => (her i hi).trans (hcr i hi)

end Sudoku.SmallCoverDPInitializeLift
