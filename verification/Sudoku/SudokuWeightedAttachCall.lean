import Sudoku.CanonicalWeightAttachProgram

/-!
Native record reversal and canonical-weight attachment in the larger Sudoku
frontend store. Both programs use fixed port maps. Their stack equations
preserve the public mask, compatibility, and width outputs while constructing
the weighted selector input on the new output stack.
-/

namespace Sudoku.SudokuWeightedInputProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 8 41
abbrev Code := Cmd 8 41

def reg3 : Fin 3 → Fin 8 := Fin.castLE (by decide)

def reversePorts : Fin 4 → Fin 41 := ![30, 31, 1, 32]

def weightPorts : Fin 10 → Fin 41 := ![1, 3, 4, 5, 6, 7, 40, 8, 9, 10]

def reverseCommand : Code := .call
  (ProgramLinking.liftProgram SubexpNormalizeProgram.reverseRecordsProgram reg3 reversePorts)

def attachCommand : Code := .call
  (ProgramLinking.liftProgram CanonicalWeightAttachProgram.program reg3 weightPorts)

private theorem reg3_injective : Function.Injective reg3 := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

private theorem reversePorts_injective : Function.Injective reversePorts := by decide

private theorem weightPorts_injective : Function.Injective weightPorts := by decide

private theorem extend_restrict {α β γ : Type*} (f : α → β)
    (hf : Function.Injective f) (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem embed_restrict {s : ℕ} (ports : Fin s → Fin 41)
    (hinj : Function.Injective ports) (d : Data) :
    embedState reg3 ports d ⟨d.regs ∘ reg3, d.stacks ∘ ports⟩ = d := by
  unfold embedState
  rw [extend_restrict _ reg3_injective, extend_restrict _ hinj]

private theorem reverse_embed_input (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 30 = ProgramEncoding.encodeRecords records)
    (houtput : d.stacks 1 = [false]) (hscratch : d.stacks 32 = []) :
    embedState reg3 reversePorts d
      (SubexpNormalizeProgram.filterState (d.regs 0) (d.regs 1) (d.regs 2)
        (ProgramEncoding.encodeRecords records) (d.stacks 31) [false] []) = d := by
  have hstate :
      SubexpNormalizeProgram.filterState (d.regs 0) (d.regs 1) (d.regs 2)
        (ProgramEncoding.encodeRecords records) (d.stacks 31) [false] [] =
      (⟨d.regs ∘ reg3, d.stacks ∘ reversePorts⟩ : State 3 4) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [SubexpPostfixControl.triple, reg3]
    · funext i
      fin_cases i <;> simp [SubexpPostfixControl.quadruple, reversePorts,
        hsource, houtput, hscratch]
  rw [hstate, embed_restrict reversePorts reversePorts_injective]

private theorem reverse_embed_output (records : List (List Bool)) (d : Data)
    (hscratch : d.stacks 32 = []) :
    (embedState reg3 reversePorts d
      (SubexpNormalizeProgram.filterState false true false [] (d.stacks 31)
        (ProgramEncoding.encodeRecords records.reverse) [])).stacks =
      Function.update (Function.update d.stacks 30 []) 1
        (ProgramEncoding.encodeRecords records.reverse) := by
  funext j
  by_cases hj : ∃ i, reversePorts i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [embedState_stack reg3 reversePorts d
      (SubexpNormalizeProgram.filterState false true false [] (d.stacks 31)
        (ProgramEncoding.encodeRecords records.reverse) []) reversePorts_injective i]
    fin_cases i <;> simp [SubexpNormalizeProgram.filterState,
      SubexpPostfixControl.quadruple, reversePorts, hscratch]
  · rw [embedState_stack_frame reg3 reversePorts d
      (SubexpNormalizeProgram.filterState false true false [] (d.stacks 31)
        (ProgramEncoding.encodeRecords records.reverse) []) j hj]
    have h30 : j ≠ 30 := by
      intro h
      exact hj ⟨0, h.symm⟩
    have h1 : j ≠ 1 := by
      intro h
      exact hj ⟨2, h.symm⟩
    simp [h30, h1]

/-- Physically supply the descending record order required by attachment. -/
theorem reverse_eval (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 30 = ProgramEncoding.encodeRecords records)
    (houtput : d.stacks 1 = [false]) (hscratch : d.stacks 32 = []) :
    ∃ t e, Eval reverseCommand t d e ∧
      e.stacks = Function.update (Function.update d.stacks 30 []) 1
        (ProgramEncoding.encodeRecords records.reverse) ∧
      t ≤ 10 * (ProgramEncoding.encodeRecords records).length := by
  obtain ⟨t, ht, htrace⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records [] []
    (d.stacks 31) (d.regs 0) (d.regs 1) (d.regs 2)
  simp only [List.append_nil] at htrace
  have hcall := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram
    reg3 reversePorts d reg3_injective reversePorts_injective
    (a := SubexpNormalizeProgram.filterState (d.regs 0) (d.regs 1) (d.regs 2)
      (ProgramEncoding.encodeRecords records) (d.stacks 31) [false] [])
    (b := SubexpNormalizeProgram.filterState false true false [] (d.stacks 31)
      (ProgramEncoding.encodeRecords records.reverse) []) htrace
  rw [reverse_embed_input records d hsource houtput hscratch] at hcall
  exact ⟨t, _, hcall, reverse_embed_output records d hscratch, ht⟩

private theorem attach_embed_input (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 1 = ProgramEncoding.encodeRecords records)
    (haux : ∀ i : Fin 10, i ≠ 0 → d.stacks (weightPorts i) = []) :
    embedState reg3 weightPorts d
      (CanonicalWeightAttachProgram.data (d.regs 0) (d.regs 1) (d.regs 2)
        (ProgramEncoding.encodeRecords records) [] [] [] [] [] [] [] [] []) = d := by
  have hstate :
      CanonicalWeightAttachProgram.data (d.regs 0) (d.regs 1) (d.regs 2)
        (ProgramEncoding.encodeRecords records) [] [] [] [] [] [] [] [] [] =
      (⟨d.regs ∘ reg3, d.stacks ∘ weightPorts⟩ : State 3 10) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [reg3]
    · funext i
      have h1 : d.stacks 3 = [] := haux 1 (by decide)
      have h2 : d.stacks 4 = [] := haux 2 (by decide)
      have h3 : d.stacks 5 = [] := haux 3 (by decide)
      have h4 : d.stacks 6 = [] := haux 4 (by decide)
      have h5 : d.stacks 7 = [] := haux 5 (by decide)
      have h6 : d.stacks 40 = [] := haux 6 (by decide)
      have h7 : d.stacks 8 = [] := haux 7 (by decide)
      have h8 : d.stacks 9 = [] := haux 8 (by decide)
      have h9 : d.stacks 10 = [] := haux 9 (by decide)
      fin_cases i <;> simp [weightPorts, hsource, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rw [hstate, embed_restrict weightPorts weightPorts_injective]

private theorem attach_embed_output (records : List (List Bool)) (d : Data)
    (haux : ∀ i : Fin 10, i ≠ 0 → d.stacks (weightPorts i) = []) :
    (embedState reg3 weightPorts d (CanonicalWeightAttachProgram.final records)).stacks =
      Function.update (Function.update d.stacks 1 []) 40
        (Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs records 0)) := by
  funext j
  by_cases hj : ∃ i, weightPorts i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [embedState_stack reg3 weightPorts d (CanonicalWeightAttachProgram.final records)
      weightPorts_injective i]
    have h1 : d.stacks 3 = [] := haux 1 (by decide)
    have h2 : d.stacks 4 = [] := haux 2 (by decide)
    have h3 : d.stacks 5 = [] := haux 3 (by decide)
    have h4 : d.stacks 6 = [] := haux 4 (by decide)
    have h5 : d.stacks 7 = [] := haux 5 (by decide)
    have h6 : d.stacks 40 = [] := haux 6 (by decide)
    have h7 : d.stacks 8 = [] := haux 7 (by decide)
    have h8 : d.stacks 9 = [] := haux 8 (by decide)
    have h9 : d.stacks 10 = [] := haux 9 (by decide)
    fin_cases i <;> simp [CanonicalWeightAttachProgram.final,
      CanonicalWeightAttachProgram.data, CanonicalRecordCountProgram.data, weightPorts,
      h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · rw [embedState_stack_frame reg3 weightPorts d
      (CanonicalWeightAttachProgram.final records) j hj]
    have h1 : j ≠ 1 := by
      intro h
      exact hj ⟨0, h.symm⟩
    have h40 : j ≠ 40 := by
      intro h
      exact hj ⟨6, h.symm⟩
    simp [h1, h40]

/-- Construct and serialize canonical binary weights on the real native
machine. The source is consumed and every auxiliary stack is restored. -/
theorem attach_eval (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 1 = ProgramEncoding.encodeRecords records)
    (haux : ∀ i : Fin 10, i ≠ 0 → d.stacks (weightPorts i) = []) :
    ∃ t e, Eval attachCommand t d e ∧
      e.stacks = Function.update (Function.update d.stacks 1 []) 40
        (Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs records 0)) ∧
      t ≤ CanonicalWeightAttachProgram.budget records + 1 := by
  obtain ⟨t, ht, he⟩ := CanonicalWeightAttachProgram.lifted_call reg3 weightPorts d
    reg3_injective weightPorts_injective records (d.regs 0) (d.regs 1) (d.regs 2)
  rw [attach_embed_input records d hsource haux] at he
  exact ⟨t, _, he, attach_embed_output records d haux, ht⟩

end Sudoku.SudokuWeightedInputProgram
