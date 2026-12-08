import Sudoku.SudokuInputPipelineProgram

/-!
The mask pipeline physically reverses its framed record stream using the
upstream fixed native program. Every record retains its original bit order.
The source is consumed, the output is replaced, and all other caller stacks
(including the separate work stack) are restored or preserved.
-/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

/-- Source, untouched work, output accumulator, and temporary payload. -/
def recordReversePorts : Fin 4 → Fin 40 := ![1, 30, 39, 31]

private theorem recordReverse_ports_injective : Function.Injective recordReversePorts := by
  decide

private theorem recordReverse_regs_injective : Function.Injective reg3 := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

private theorem recordReverse_extend_restrict {α β γ : Type*} (f : α → β)
    (hf : Function.Injective f) (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem recordReverse_embed_restrict (d : Data) :
    embedState reg3 recordReversePorts d
      ⟨d.regs ∘ reg3, d.stacks ∘ recordReversePorts⟩ = d := by
  unfold embedState
  rw [recordReverse_extend_restrict _ recordReverse_regs_injective,
    recordReverse_extend_restrict _ recordReverse_ports_injective]

private theorem recordReverse_embed_input (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 1 = ProgramEncoding.encodeRecords records)
    (houtput : d.stacks 39 = [false]) (hscratch : d.stacks 31 = []) :
    embedState reg3 recordReversePorts d
      (SubexpNormalizeProgram.filterState (d.regs 0) (d.regs 1) (d.regs 2)
        (ProgramEncoding.encodeRecords records) (d.stacks 30) [false] []) = d := by
  have hstate :
      SubexpNormalizeProgram.filterState (d.regs 0) (d.regs 1) (d.regs 2)
        (ProgramEncoding.encodeRecords records) (d.stacks 30) [false] [] =
      (⟨d.regs ∘ reg3, d.stacks ∘ recordReversePorts⟩ : State 3 4) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [SubexpPostfixControl.triple, reg3]
    · funext i
      fin_cases i <;> simp [SubexpPostfixControl.quadruple, recordReversePorts,
        hsource, houtput, hscratch]
  rw [hstate, recordReverse_embed_restrict]

private theorem recordReverse_embed_output (records : List (List Bool)) (d : Data)
    (hscratch : d.stacks 31 = []) :
    (embedState reg3 recordReversePorts d
      (SubexpNormalizeProgram.filterState false true false [] (d.stacks 30)
        (ProgramEncoding.encodeRecords records.reverse) [])).stacks =
      Function.update (Function.update d.stacks 1 []) 39
        (ProgramEncoding.encodeRecords records.reverse) := by
  funext j
  by_cases hj : ∃ i, recordReversePorts i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [embedState_stack reg3 recordReversePorts d
      (SubexpNormalizeProgram.filterState false true false [] (d.stacks 30)
        (ProgramEncoding.encodeRecords records.reverse) []) recordReverse_ports_injective i]
    fin_cases i <;> simp [SubexpNormalizeProgram.filterState,
      SubexpPostfixControl.quadruple, recordReversePorts, hscratch]
  · rw [embedState_stack_frame reg3 recordReversePorts d
      (SubexpNormalizeProgram.filterState false true false [] (d.stacks 30)
        (ProgramEncoding.encodeRecords records.reverse) []) j hj]
    have h1 : j ≠ 1 := by
      intro h
      exact hj ⟨0, h.symm⟩
    have h39 : j ≠ 39 := by
      intro h
      exact hj ⟨2, h.symm⟩
    simp [h1, h39]

/-- The actual linear-time reversal call, including the upstream compiled
return instruction. No mathematical list reversal is used as an instruction. -/
theorem reverseRecords_eval (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 1 = ProgramEncoding.encodeRecords records)
    (houtput : d.stacks 39 = [false]) (hscratch : d.stacks 31 = []) :
    ∃ t e, Eval reverseRecords t d e ∧
      e.stacks = Function.update (Function.update d.stacks 1 []) 39
        (ProgramEncoding.encodeRecords records.reverse) ∧
      t ≤ 10 * (ProgramEncoding.encodeRecords records).length := by
  obtain ⟨t, ht, htrace⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records [] []
    (d.stacks 30) (d.regs 0) (d.regs 1) (d.regs 2)
  simp only [List.append_nil] at htrace
  have hcall := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram
    reg3 recordReversePorts d recordReverse_regs_injective recordReverse_ports_injective
    (a := SubexpNormalizeProgram.filterState (d.regs 0) (d.regs 1) (d.regs 2)
      (ProgramEncoding.encodeRecords records) (d.stacks 30) [false] [])
    (b := SubexpNormalizeProgram.filterState false true false [] (d.stacks 30)
      (ProgramEncoding.encodeRecords records.reverse) []) htrace
  rw [recordReverse_embed_input records d hsource houtput hscratch] at hcall
  exact ⟨t, _, hcall, recordReverse_embed_output records d hscratch, ht⟩

end Sudoku.SudokuInputPipelineProgram
