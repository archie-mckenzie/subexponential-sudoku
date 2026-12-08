import Sudoku.OuterGreedySetup
import Sudoku.OuterGreedyCore

/-!
# Concrete outer call to the greedy container program

All seven core inputs are copied from the caller's preserved masters.
Threshold and width construction, every fingerprint, output capture and
workspace erasure are part of the fixed executing command below.
-/
namespace Sudoku.OuterGreedyStage

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

abbrev coreRegisters : Fin 20 → Fin 40 := registers (by decide)
abbrev coreStacks : Fin 64 → Fin 160 := «stacks» (by decide)

abbrev callCore : Code := .call
  (ProgramLinking.liftProgram OuterGreedyCore.program coreRegisters coreStacks)
abbrev capture : Code := copy 47 Port.output
abbrev command : Code := .seq OuterGreedySetup.command
  (.seq callCore (.seq capture resetCore))
abbrev program := compiled command Port.canonical Port.output

def localInput (a : Data) : OuterGreedyCore.Data :=
  projectState coreRegisters coreStacks (OuterGreedySetup.result a)

def bound (m r ell d : ℕ) (a : Data) : ℕ :=
  20 * OuterGreedySetup.sourceSum a +
    10 * OuterGreedyCore.bound m r ell d (localInput a) + 300

structure Ready {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a : Data) : Prop where
  core : CoreEmpty a
  temporary : a.stacks Port.temporary = []
  output : a.stacks Port.output = []
  family : a.stacks Port.canonical = GreedyRoundProgram.familyWire rows
  ground : a.stacks Port.retained = GreedyActiveProgram.mask ground
  ellBinary : BinaryArithmetic.toNat (a.stacks 70) = ell
  degreeBinary : BinaryArithmetic.toNat (a.stacks 74) = d
  ellUnary : a.stacks 87 = false :: List.replicate ell true

private theorem outside_stack (j : Fin 160) (hj : 64 ≤ j.val) :
    ¬ ∃ i, coreStacks i = j := by
  rintro ⟨i, he⟩
  have hv := congrArg Fin.val he
  change i.val = j.val at hv
  omega

private theorem outside_register (j : Fin 40) (hj : 20 ≤ j.val) :
    ¬ ∃ i, coreRegisters i = j := by
  rintro ⟨i, he⟩
  have hv := congrArg Fin.val he
  change i.val = j.val at hv
  omega

theorem local_ready {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a : Data)
    (ha : Ready ground rows ell d a) :
    OuterGreedyCore.Ready ground rows ell d (localInput a) := by
  have hs := OuterGreedySetup.result_stacks a ha.core
  constructor
  · simpa [localInput, projectState, hs, OuterGreedySetup.stackResult,
      coreStacks, «stacks»] using ha.family
  · simpa [localInput, projectState, hs, OuterGreedySetup.stackResult,
      coreStacks, «stacks»] using ha.ground
  · simpa [localInput, projectState, hs, OuterGreedySetup.stackResult,
      coreStacks, «stacks»] using ha.ellBinary
  · simpa [localInput, projectState, hs, OuterGreedySetup.stackResult,
      coreStacks, «stacks»] using ha.degreeBinary
  · simp [localInput, projectState, hs, OuterGreedySetup.stackResult,
      coreStacks, «stacks», ha.ellUnary]
  · intro j hj
    have hnot : coreStacks j ∉ ([42,43,44,45,46,48,51] : List (Fin 160)) := by
      have h : ∀ i : Fin 64, i ∈ GreedyAllFingerprintsProgram.Native.completedScratch →
          coreStacks i ∉ ([42,43,44,45,46,48,51] : List (Fin 160)) := by decide
      exact h j hj
    change (OuterGreedySetup.result a).stacks (coreStacks j) = []
    exact (OuterGreedySetup.result_stack_frame a ha.core _ hnot).trans (ha.core.1 j)
  · change (OuterGreedySetup.result a).stacks (61 : Fin 160) = []
    exact (OuterGreedySetup.result_stack_frame a ha.core 61 (by decide)).trans (ha.core.1 61)
  · change (OuterGreedySetup.result a).stacks (47 : Fin 160) = []
    exact (OuterGreedySetup.result_stack_frame a ha.core 47 (by decide)).trans (ha.core.1 47)

noncomputable def called (a : Data) (b : OuterGreedyCore.Data) : Data :=
  embedState coreRegisters coreStacks (OuterGreedySetup.result a) b

noncomputable def captured (a : Data) (b : OuterGreedyCore.Data) : Data :=
  RecoveryProgramStack.copyState 47 Port.output Reg.value Reg.present (called a b)

noncomputable def result (a : Data) (b : OuterGreedyCore.Data) : Data :=
  CallWorkspace.resetState Reg.value Reg.present
    OuterPreprocessingPorts.coreStacks OuterPreprocessingPorts.coreRegisters (captured a b)

private theorem captured_core (a : Data) (b : OuterGreedyCore.Data) (j : Fin 64) :
    (captured a b).stacks (coreStacks j) = b.stacks j := by
  have hj : coreStacks j ≠ Port.output := by
    intro h
    exact outside_stack Port.output (by decide) ⟨j,h⟩
  simp only [captured, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hj]
  exact embedState_stack coreRegisters coreStacks _ b (stacks_injective (by decide)) j

theorem result_core (a : Data) (b : OuterGreedyCore.Data) : CoreEmpty (result a b) := by
  constructor
  · intro i
    rw [result, CallWorkspace.reset_stack, if_pos]
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  · intro i
    apply CallWorkspace.reset_register
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩

theorem result_frame (a : Data) (b : OuterGreedyCore.Data) (ha : CoreEmpty a)
    (j : Fin 160) (hj : 64 ≤ j.val) (ho : j ≠ Port.output) :
    (result a b).stacks j = a.stacks j := by
  have hnot : j ∉ OuterPreprocessingPorts.coreStacks := by
    intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact outside_stack j hj ⟨i,hi⟩
  have hfields : j ∉ ([42,43,44,45,46,48,51] : List (Fin 160)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hj
  rw [result, CallWorkspace.reset_stack, if_neg hnot]
  simp only [captured, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne ho]
  exact (embedState_stack_frame coreRegisters coreStacks _ b j (outside_stack j hj)).trans
    (OuterGreedySetup.result_stack_frame a ha j hfields)

theorem result_output (a : Data) (b : OuterGreedyCore.Data) (ha : CoreEmpty a)
    (hout : a.stacks Port.output = []) :
    (result a b).stacks Port.output = b.stacks 47 := by
  have hnot : Port.output ∉ OuterPreprocessingPorts.coreStacks := by
    intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact outside_stack Port.output (by decide) ⟨i,hi⟩
  rw [result, CallWorkspace.reset_stack, if_neg hnot]
  simp only [captured, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_self]
  have h47 : (called a b).stacks 47 = b.stacks 47 :=
    embedState_stack coreRegisters coreStacks _ b (stacks_injective (by decide)) 47
  have h134 : (called a b).stacks Port.output = [] := by
    exact (embedState_stack_frame coreRegisters coreStacks _ b Port.output
      (outside_stack Port.output (by decide))).trans
      ((OuterGreedySetup.result_stack_frame a ha Port.output (by decide)).trans hout)
  rw [h47, h134, List.append_nil]

/-- The high input masters are preserved exactly, and the reused core is
physically empty on return. No arbitrary caller-frame bits enter the bound. -/
theorem command_eval {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d a) :
    ∃ time final, Eval command time a final ∧ time ≤ bound m rows.length ell d a ∧
      CoreEmpty final ∧
      final.stacks = Function.update a.stacks Port.output
        (GreedyAllFingerprintsCorrectness.outputWire ground rows ell d) := by
  let input := localInput a
  obtain ⟨t, b, ht, htime, hout, hbits⟩ := OuterGreedyCore.program_trace
    ground rows hn ell d hsmall input (local_ready ground rows ell d a ha)
  change t ≤ OuterGreedyCore.bound m rows.length ell d (localInput a) at htime
  have hsetup := OuterGreedySetup.command_eval a ha.core ha.temporary
  have hcall : Eval callCore t (OuterGreedySetup.result a) (called a b) :=
    eval_call_from_state OuterGreedyCore.program coreRegisters coreStacks
      (OuterGreedySetup.result a) (registers_injective (by decide))
      (stacks_injective (by decide)) ht
  have htmp : (called a b).stacks Port.temporary = [] :=
    (embedState_stack_frame coreRegisters coreStacks _ b Port.temporary
      (outside_stack Port.temporary (by decide))).trans
      ((OuterGreedySetup.result_stack_frame a ha.core Port.temporary (by decide)).trans ha.temporary)
  have hcopy := RecoveryProgramStack.copy_eval (47 : Fin 160) Port.output Port.temporary
    Reg.value Reg.present (by decide) (by decide) (by decide) (by decide) (called a b) htmp
  have hreset := CallWorkspace.reset_eval Reg.value Reg.present
    OuterPreprocessingPorts.coreStacks OuterPreprocessingPorts.coreRegisters (captured a b)
  have h47 : (called a b).stacks 47 = b.stacks 47 :=
    embedState_stack coreRegisters coreStacks _ b (stacks_injective (by decide)) 47
  have hinput : stackBits input.stacks ≤ OuterGreedySetup.sourceSum a :=
    OuterGreedySetup.result_core_bits_le a ha.core
  have hword : (b.stacks 47).length ≤ stackBits b.stacks :=
    GreedyPreparationProgram.stack_length_le b 47
  have hsum : (OuterPreprocessingPorts.coreStacks.map
      (fun j => ((captured a b).stacks j).length)).sum = stackBits b.stacks := by
    simp only [OuterPreprocessingPorts.coreStacks, List.map_map, Function.comp_def,
      captured_core]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hcleanup := CallWorkspace.reset_time_le Reg.value Reg.present
    OuterPreprocessingPorts.coreStacks OuterPreprocessingPorts.coreRegisters (captured a b)
  rw [hsum] at hcleanup
  have h64 : OuterPreprocessingPorts.coreStacks.length = 64 := by
    simp [OuterPreprocessingPorts.coreStacks]
  have h32 : OuterPreprocessingPorts.coreRegisters.length = 32 := by
    simp [OuterPreprocessingPorts.coreRegisters]
  rw [h64, h32] at hcleanup
  let total := (7 * OuterGreedySetup.sourceSum a + 36) +
    (t + ((7 * ((called a b).stacks 47).length + 5) +
      (CallWorkspace.clearTime Reg.value Reg.present OuterPreprocessingPorts.coreStacks
        (captured a b) + OuterPreprocessingPorts.coreRegisters.length)))
  refine ⟨total, result a b, hsetup.seq (hcall.seq (hcopy.seq hreset)), ?_, result_core a b, ?_⟩
  · unfold total bound
    rw [h47]
    omega
  · funext j
    by_cases hj : j.val < 64
    · let i : Fin 64 := ⟨j.val, hj⟩
      have he : coreStacks i = j := Fin.ext rfl
      have ho : j ≠ Port.output := by
        intro h
        have hv := congrArg Fin.val h
        change j.val = 134 at hv
        omega
      rw [Function.update_of_ne ho, ← he]
      exact (result_core a b).1 i |>.trans (ha.core.1 i).symm
    · have hhigh : 64 ≤ j.val := Nat.le_of_not_lt hj
      by_cases ho : j = Port.output
      · subst j
        simpa only [Function.update_self] using (result_output a b ha.core ha.output).trans hout
      · simpa only [Function.update_of_ne ho] using result_frame a b ha.core j hhigh ho

theorem bound_le {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a : Data)
    (ha : Ready ground rows ell d a) :
    bound m rows.length ell d a ≤
      10^114 * (OuterGreedySetup.sourceSum a + m + rows.length + ell + ell*d + 2)^24 := by
  let X := OuterGreedySetup.sourceSum a + m + rows.length + ell + ell*d + 2
  have hX : 0 < X := by dsimp [X]; omega
  have hL : OuterGreedySetup.sourceSum a ≤ X := by dsimp [X]; omega
  have hXpow : X ≤ X^24 := Nat.le_self_pow (by decide : 24 ≠ 0) X
  have hOne : 1 ≤ X^24 := (by omega : 1 ≤ X).trans hXpow
  have hc := OuterGreedyCore.bound_le ground rows ell d (localInput a)
    (local_ready ground rows ell d a ha) (OuterGreedySetup.sourceSum a)
    (OuterGreedySetup.result_core_bits_le a ha.core)
  change OuterGreedyCore.bound m rows.length ell d (localInput a) ≤ 10^110 * X^24 at hc
  unfold bound
  change 20 * OuterGreedySetup.sourceSum a +
    10 * OuterGreedyCore.bound m rows.length ell d (localInput a) + 300 ≤ 10^114 * X^24
  omega

theorem program_runs {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d a) :
    ∃ final, CoreEmpty final ∧
      final.stacks = Function.update a.stacks Port.output
        (GreedyAllFingerprintsCorrectness.outputWire ground rows ell d) ∧
      RunsIn program (bound m rows.length ell d a + 1)
        (a.withPC (some program.entry)) (final.withPC none) := by
  obtain ⟨t, final, he, ht, hc, hs⟩ := command_eval ground rows hn ell d hsmall a ha
  exact ⟨final, hc, hs, t+1, by omega, compiled_halt_trace he Port.canonical Port.output⟩

theorem primitive_runs {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d a) :
    ∃ final, CoreEmpty final ∧
      final.stacks = Function.update a.stacks Port.output
        (GreedyAllFingerprintsCorrectness.outputWire ground rows ell d) ∧
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program * (bound m rows.length ell d a + 1))
        (BitProgram.primitiveCfg program (a.withPC (some program.entry)))
        (BitProgram.primitiveCfg program (final.withPC none)) := by
  obtain ⟨final, hc, hs, hr⟩ := program_runs ground rows hn ell d hsmall a ha
  exact ⟨final, hc, hs, BitProgram.primitive_execution program hr⟩

private theorem absorb_halt (n t : ℕ) (hn : 0 < n) (ht : t ≤ 10^114 * n) :
    t + 1 ≤ 10^115 * n := by omega

theorem complete_bound_le {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a : Data)
    (ha : Ready ground rows ell d a) :
    bound m rows.length ell d a + 1 ≤
      10^115 * (OuterGreedySetup.sourceSum a + m + rows.length + ell + ell*d + 2)^24 := by
  exact absorb_halt _ _ (Nat.pow_pos (by omega)) (bound_le ground rows ell d a ha)

end Sudoku.OuterGreedyStage
