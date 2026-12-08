import Sudoku.OuterPreprocessingPorts
import Sudoku.ParameterPreparationProgram
import Sudoku.GreedySmallSizeGuardProgram
import Sudoku.MeasuredSATCall

/-!
# The paid parameter stage of the outer preprocessing machine

One fixed command copies the binary universe size, computes its schedule,
tests the finite-size guard, retains the parameter words, and clears the
whole reusable core. The bank storage estimate follows from the actual
parameter program's source trace.
-/

namespace Sudoku.OuterParameterStage

set_option maxHeartbeats 2000000

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

attribute [local simp] Port.size Port.temporary Reg.large Reg.value Reg.present

abbrev register : Fin 8 → Fin 40 := registers (by decide)
abbrev guardStacks : Fin 2 → Fin 160 := «stacks» (by decide)

def copied (src dst : Fin 160) (a : Data) : Data :=
  RecoveryProgramStack.copyState src dst Reg.value Reg.present a

@[simp] theorem copied_stack (src dst : Fin 160) (a : Data) (j : Fin 160) :
    (copied src dst a).stacks j =
      if j = dst then a.stacks src ++ a.stacks dst else a.stacks j := by
  simp [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_apply]

theorem copied_register (src dst : Fin 160) (a : Data) (j : Fin 40)
    (hv : j ≠ Reg.value) (hp : j ≠ Reg.present) :
    (copied src dst a).regs j = a.regs j :=
  StackRoutines.readRegs_frame a.regs Reg.value Reg.present j none hv hp

theorem copy_eval (src dst : Fin 160) (a : Data)
    (hsd : src ≠ dst) (hst : src ≠ Port.temporary) (htd : Port.temporary ≠ dst)
    (htmp : a.stacks Port.temporary = []) :
    Eval (copy src dst) (7 * (a.stacks src).length + 5) a (copied src dst a) :=
  RecoveryProgramStack.copy_eval src dst Port.temporary Reg.value Reg.present
    hsd hst htd (by decide) a htmp

theorem mem_coreStacks (j : Fin 160) : j ∈ coreStacks ↔ j.val < 64 := by
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact i.isLt
  · intro hj
    exact List.mem_map.mpr ⟨⟨j.val, hj⟩, by simp, Fin.ext rfl⟩

theorem mem_coreRegisters (j : Fin 40) : j ∈ coreRegisters ↔ j.val < 32 := by
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact i.isLt
  · intro hj
    exact List.mem_map.mpr ⟨⟨j.val, hj⟩, by simp, Fin.ext rfl⟩

theorem parameter_not_low (j : Fin 160) (hj : j.val < 64) :
    ¬ ∃ i, parameterStacks i = j := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  change 64 + i.val = j.val at hv
  omega

theorem parameter_not_high (j : Fin 160) (hj : 89 ≤ j.val) :
    ¬ ∃ i, parameterStacks i = j := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  change 64 + i.val = j.val at hv
  omega

theorem register_not_high (j : Fin 40) (hj : 8 ≤ j.val) :
    ¬ ∃ i, register i = j := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  change i.val = j.val at hv
  omega

theorem guard_not_high (j : Fin 160) (hj : 2 ≤ j.val) :
    ¬ ∃ i, guardStacks i = j := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  change i.val = j.val at hv
  omega

structure Ready (a : Data) : Prop where
  core : CoreEmpty a
  parameter : ∀ i, a.stacks (parameterStacks i) = []
  temporary : a.stacks Port.temporary = []

abbrev parameterCall : Code := .call (ProgramLinking.liftProgram
  ParameterPreparationProgram.program register parameterStacks)

abbrev parameters : Code := .seq (copy Port.size 64) parameterCall

noncomputable def parameterState (a : Data) (d : ParameterPreparationProgram.Data) : Data :=
  embedState register parameterStacks (copied Port.size 64 a) d

theorem parameters_eval (a : Data) (ha : Ready a) :
    ∃ t : ℕ, ∃ d : ParameterPreparationProgram.Data,
      Eval parameters t a (parameterState a d) ∧
      t ≤ 7 * (a.stacks Port.size).length + 5 +
        ParameterPreparationProgram.timeBound
          (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length ∧
      ParameterPreparationProgram.Result (BinaryArithmetic.toNat (a.stacks Port.size)) d ∧
      stackBits d.stacks ≤ (a.stacks Port.size).length +
        ParameterPreparationProgram.timeBound
          (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length := by
  let c := copied Port.size 64 a
  obtain ⟨d, ⟨t, ht, htrace⟩, hd⟩ :=
    ParameterPreparationProgram.source_correct (a.stacks Port.size)
  have hproject : projectState register parameterStacks c =
      StructuredProgram.ioState (0 : Fin 25) (a.stacks Port.size) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      have hv : register i ≠ Reg.value := by
        intro h; have hv := congrArg Fin.val h
        change i.val = 36 at hv
        omega
      have hp : register i ≠ Reg.present := by
        intro h; have hp := congrArg Fin.val h
        change i.val = 37 at hp
        omega
      change (copied Port.size 64 a).regs (register i) = false
      rw [copied_register _ _ _ _ hv hp]
      exact ha.core.2 ⟨i.val, by omega⟩
    · funext i
      change c.stacks (parameterStacks i) = if i = 0 then a.stacks Port.size else []
      have hi : parameterStacks i = (64 : Fin 160) ↔ i = 0 := by
        constructor
        · intro h
          apply Fin.ext
          have hv := congrArg Fin.val h
          change 64 + i.val = 64 at hv
          omega
        · rintro rfl; rfl
      have h64 : a.stacks (64 : Fin 160) = [] := ha.parameter 0
      simp [c, copied_stack, hi, h64, ha.parameter i]
  have ht' : Trace ParameterPreparationProgram.program t
      ((projectState register parameterStacks c).withPC
        (some ParameterPreparationProgram.program.entry)) (d.withPC none) := by
    rw [hproject]
    exact htrace
  have hp := eval_call_from_state ParameterPreparationProgram.program
    register parameterStacks c (registers_injective (by decide))
    parameterStacks_injective ht'
  have hc := copy_eval Port.size 64 a (by decide) (by decide) (by decide) ha.temporary
  have hbits := trace_dataBits ParameterPreparationProgram.program htrace
  rw [initial_dataBits] at hbits
  have hbits' : stackBits d.stacks ≤ (a.stacks Port.size).length + t := by
    simpa only [dataBits, StructuredProgram.State.withPC] using hbits
  exact ⟨7 * (a.stacks Port.size).length + 5 + t, d, hc.seq hp,
    Nat.add_le_add_left ht _, hd, hbits'.trans (Nat.add_le_add_left ht _)⟩

theorem parameterState_stack (a : Data) (d : ParameterPreparationProgram.Data) (i : Fin 25) :
    (parameterState a d).stacks (parameterStacks i) = d.stacks i :=
  embedState_stack register parameterStacks _ d parameterStacks_injective i

theorem parameterState_low (a : Data) (d : ParameterPreparationProgram.Data) (j : Fin 160)
    (hj : j.val < 64) : (parameterState a d).stacks j = a.stacks j := by
  rw [parameterState, embedState_stack_frame _ _ _ _ j (parameter_not_low j hj)]
  have h64 : j ≠ (64 : Fin 160) := by intro h; subst j; norm_num at hj
  simp [copied_stack, h64]

theorem parameterState_high (a : Data) (d : ParameterPreparationProgram.Data) (j : Fin 160)
    (hj : 89 ≤ j.val) : (parameterState a d).stacks j = a.stacks j := by
  rw [parameterState, embedState_stack_frame _ _ _ _ j (parameter_not_high j hj)]
  have h64 : j ≠ (64 : Fin 160) := by intro h; subst j; norm_num at hj
  simp [copied_stack, h64]

theorem parameterState_register (a : Data) (d : ParameterPreparationProgram.Data) (j : Fin 40)
    (hj : 8 ≤ j.val) (hv : j ≠ Reg.value) (hp : j ≠ Reg.present) :
    (parameterState a d).regs j = a.regs j := by
  rw [parameterState, embedState_register_frame _ _ _ _ j (register_not_high j hj)]
  exact copied_register _ _ _ _ hv hp

abbrev guardCall : Code := .call (ProgramLinking.liftProgram
  GreedySmallSizeGuardProgram.program register guardStacks)

/-- Copy register zero using two genuine Boolean instructions. -/
abbrev saveGuard : Code := .seq (.base (.atom (.bnot Reg.large 0)))
  (.base (.atom (.bnot Reg.large Reg.large)))

def saved (a : Data) : Data := ⟨Function.update a.regs Reg.large (a.regs 0), a.stacks⟩

theorem saveGuard_eval (a : Data) : Eval saveGuard 2 a (saved a) := by
  have h := (Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.bnot Reg.large 0) a)).seq
      (Eval.base (StructuredProgram.Eval.atom
        (StructuredProgram.Atom.bnot Reg.large Reg.large) _))
  simpa [saved, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr] using h

abbrev guard : Code := .seq (copy 64 0)
  (.seq (copy 76 1) (.seq guardCall (.seq saveGuard resetCore)))

noncomputable def guardLocal (a : Data) (rf : Fin 8 → Bool) : Data :=
  embedState register guardStacks (copied 76 1 (copied 64 0 a))
    (GreedySmallSizeGuardProgram.data rf [] [])

noncomputable def guarded (a : Data) (rf : Fin 8 → Bool) : Data :=
  CallWorkspace.resetState Reg.value Reg.present coreStacks coreRegisters
    (saved (guardLocal a rf))

theorem guardLocal_stacks (a : Data) (rf : Fin 8 → Bool)
    (hempty : ∀ i : Fin 64, a.stacks («stacks» (by decide) i) = []) :
    (guardLocal a rf).stacks = a.stacks := by
  funext j
  by_cases hj0 : j = 0
  · subst j
    have he := embedState_stack register guardStacks
      (copied 76 1 (copied 64 0 a))
      (GreedySmallSizeGuardProgram.data rf [] []) (stacks_injective (by decide)) 0
    change (guardLocal a rf).stacks (0 : Fin 160) = [] at he
    exact he.trans (hempty 0).symm
  · by_cases hj1 : j = 1
    · subst j
      have he := embedState_stack register guardStacks
        (copied 76 1 (copied 64 0 a))
        (GreedySmallSizeGuardProgram.data rf [] []) (stacks_injective (by decide)) 1
      change (guardLocal a rf).stacks (1 : Fin 160) = [] at he
      exact he.trans (hempty 1).symm
    · have hj : 2 ≤ j.val := by
        have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        omega
      rw [guardLocal, embedState_stack_frame _ _ _ _ j (guard_not_high j hj)]
      simp [copied_stack, hj0, hj1]

theorem guarded_core (a : Data) (rf : Fin 8 → Bool) : CoreEmpty (guarded a rf) := by
  constructor
  · intro i
    rw [guarded, CallWorkspace.reset_stack, if_pos]
    exact (mem_coreStacks _).mpr i.isLt
  · intro i
    exact CallWorkspace.reset_register _ _ _ _ _ _ ((mem_coreRegisters _).mpr i.isLt)

theorem guarded_stack (a : Data) (rf : Fin 8 → Bool) (j : Fin 160)
    (hj : 64 ≤ j.val) : (guarded a rf).stacks j = a.stacks j := by
  rw [guarded, CallWorkspace.reset_stack,
    if_neg (by rw [mem_coreStacks]; omega)]
  change (guardLocal a rf).stacks j = a.stacks j
  rw [guardLocal, embedState_stack_frame _ _ _ _ j (guard_not_high j (by omega))]
  have h0 : j ≠ (0 : Fin 160) := by intro h; subst j; norm_num at hj
  have h1 : j ≠ (1 : Fin 160) := by intro h; subst j; norm_num at hj
  simp [copied_stack, h0, h1]

theorem guarded_large (a : Data) (rf : Fin 8 → Bool) :
    (guarded a rf).regs Reg.large = rf 0 := by
  simp only [guarded, CallWorkspace.resetState, RegisterResetProgram.cleared,
    if_neg (show Reg.large ∉ coreRegisters by rw [mem_coreRegisters]; decide)]
  rw [CallWorkspace.clearedMany_register _ _ _ _ _ (by decide) (by decide)]
  simp only [saved, Function.update_same]
  exact embedState_register register guardStacks _ _ (registers_injective (by decide)) 0

theorem guarded_register (a : Data) (rf : Fin 8 → Bool) (j : Fin 40)
    (hj : 32 ≤ j.val) (hl : j ≠ Reg.large) (hv : j ≠ Reg.value)
    (hp : j ≠ Reg.present) : (guarded a rf).regs j = a.regs j := by
  simp only [guarded, CallWorkspace.resetState, RegisterResetProgram.cleared,
    if_neg (show j ∉ coreRegisters by rw [mem_coreRegisters]; omega)]
  rw [CallWorkspace.clearedMany_register _ _ _ _ _ hv hp]
  simp only [saved, Function.update_of_ne hl]
  rw [guardLocal, embedState_register_frame _ _ _ _ j (register_not_high j (by omega)),
    copied_register _ _ _ _ hv hp, copied_register _ _ _ _ hv hp]

theorem guard_eval (a : Data)
    (hempty : ∀ i : Fin 64, a.stacks («stacks» (by decide) i) = [])
    (htmp : a.stacks Port.temporary = []) :
    ∃ t : ℕ, ∃ rf : Fin 8 → Bool, Eval guard t a (guarded a rf) ∧
      t ≤ 7 * (a.stacks 64).length + 7 * (a.stacks 76).length +
        10 * max (a.stacks 64).length (a.stacks 76).length + 244 ∧
      rf 0 = decide (BinaryArithmetic.toNat (a.stacks 76) ≤
        BinaryArithmetic.toNat (a.stacks 64)) := by
  let c := copied 76 1 (copied 64 0 a)
  have hc1 := copy_eval 64 0 a (by decide) (by decide) (by decide) htmp
  have hc2 := copy_eval 76 1 (copied 64 0 a) (by decide) (by decide) (by decide)
    (by simpa [copied_stack] using htmp)
  have hproject : projectState register guardStacks c =
      GreedySmallSizeGuardProgram.data (c.regs ∘ register) (a.stacks 64) (a.stacks 76) := by
    have hz0 : a.stacks (0 : Fin 160) = [] := hempty 0
    have hz1 : a.stacks (1 : Fin 160) = [] := hempty 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;>
        simp [projectState, guardStacks, «stacks», c, copied_stack,
          GreedySmallSizeGuardProgram.data, SubexpGuardProgram.Compare.operandStacks,
          hz0, hz1]
  obtain ⟨rf, ht, hvalue⟩ := GreedySmallSizeGuardProgram.guard_trace
    (c.regs ∘ register) (a.stacks 64) (a.stacks 76)
  have ht' : Trace GreedySmallSizeGuardProgram.program
      (10 * max (a.stacks 64).length (a.stacks 76).length + 8)
      ((projectState register guardStacks c).withPC
        (some GreedySmallSizeGuardProgram.program.entry))
      ((GreedySmallSizeGuardProgram.data rf [] []).withPC none) := by
    rw [hproject]
    exact ht
  have hg := eval_call_from_state GreedySmallSizeGuardProgram.program
    register guardStacks c (registers_injective (by decide))
    (stacks_injective (by decide)) ht'
  have hs := saveGuard_eval (guardLocal a rf)
  have hr := CallWorkspace.reset_eval Reg.value Reg.present coreStacks coreRegisters
    (saved (guardLocal a rf))
  have hsum : (coreStacks.map
      (fun j => ((saved (guardLocal a rf)).stacks j).length)).sum = 0 := by
    have hzero : ∀ ps : List (Fin 160),
        (∀ j ∈ ps, ((saved (guardLocal a rf)).stacks j).length = 0) →
        (ps.map (fun j => ((saved (guardLocal a rf)).stacks j).length)).sum = 0 := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons j ps ih =>
        intro hz
        have hj := hz j (by simp)
        have hps := ih (fun k hk => hz k (by simp [hk]))
        simp only [List.map_cons, List.sum_cons, hj, hps, zero_add]
    apply hzero
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    change ((guardLocal a rf).stacks («stacks» (by decide) i)).length = 0
    rw [guardLocal_stacks a rf hempty, hempty i]
    rfl
  have hreset := CallWorkspace.reset_time_le Reg.value Reg.present coreStacks coreRegisters
    (saved (guardLocal a rf))
  rw [hsum] at hreset
  have hls : coreStacks.length = 64 := by simp [coreStacks]
  have hlr : coreRegisters.length = 32 := by simp [coreRegisters]
  rw [hls, hlr] at hreset
  norm_num only at hreset
  have hall := hc1.seq (hc2.seq (hg.seq (hs.seq hr)))
  refine ⟨_, rf, hall, ?_, hvalue⟩
  have hlen : ((copied 64 0 a).stacks (76 : Fin 160)).length = (a.stacks 76).length := by
    simp [copied_stack]
  simp only [hlen]
  omega

abbrev command : Code := .seq parameters guard

def bound (U L : ℕ) : ℕ :=
  32 * (L + ParameterPreparationProgram.timeBound U L + 10)

structure Result (a b : Data) (d : ParameterPreparationProgram.Data) : Prop where
  parameters : ParameterPreparationProgram.Result (BinaryArithmetic.toNat (a.stacks Port.size)) d
  bank : ∀ i, b.stacks (parameterStacks i) = d.stacks i
  storage : stackBits d.stacks ≤ (a.stacks Port.size).length +
    ParameterPreparationProgram.timeBound
      (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length
  core : CoreEmpty b
  large : b.regs Reg.large = decide
    (4 * ComputableContainerSchedule.fingerprintLimit
      (BinaryArithmetic.toNat (a.stacks Port.size)) ≤
        BinaryArithmetic.toNat (a.stacks Port.size))
  highStacks : ∀ j, 89 ≤ j.val → b.stacks j = a.stacks j
  highRegisters : ∀ j, 32 ≤ j.val → j ≠ Reg.large → j ≠ Reg.value →
    j ≠ Reg.present → b.regs j = a.regs j

private theorem combine_bound (L T tp tg x y S : ℕ)
    (hp : tp ≤ 7 * L + 5 + T)
    (hg : tg ≤ 7 * x + 7 * y + 10 * max x y + 244)
    (hS : S ≤ L + T) (hx : x ≤ S) (hy : y ≤ S) :
    tp + tg ≤ 32 * (L + T + 10) := by
  have hm : max x y ≤ S := max_le hx hy
  omega

theorem command_eval (a : Data) (ha : Ready a) :
    ∃ t : ℕ, ∃ b : Data, ∃ d : ParameterPreparationProgram.Data,
      Eval command t a b ∧
      t ≤ bound (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length ∧
      Result a b d := by
  obtain ⟨tp, d, hp, htp, hd, hstorage⟩ := parameters_eval a ha
  have hcore : ∀ i : Fin 64,
      (parameterState a d).stacks («stacks» (by decide) i) = [] := by
    intro i
    rw [parameterState_low a d _ i.isLt]
    exact ha.core.1 i
  have htmp : (parameterState a d).stacks Port.temporary = [] := by
    rw [parameterState_high a d _ (by decide)]
    exact ha.temporary
  obtain ⟨tg, rf, hg, htg, hrf⟩ := guard_eval (parameterState a d) hcore htmp
  have h64 : (parameterState a d).stacks 64 = d.stacks 0 :=
    parameterState_stack a d 0
  have h76 : (parameterState a d).stacks 76 = d.stacks 12 :=
    parameterState_stack a d 12
  have hwidth (i : Fin 25) : (d.stacks i).length ≤ stackBits d.stacks :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((d.stacks j).length)) (Finset.mem_univ i)
  refine ⟨tp + tg, guarded (parameterState a d) rf, d, hp.seq hg, ?_, ?_⟩
  · rw [h64, h76] at htg
    exact combine_bound (a.stacks Port.size).length
      (ParameterPreparationProgram.timeBound (BinaryArithmetic.toNat (a.stacks Port.size))
        (a.stacks Port.size).length) tp tg (d.stacks 0).length (d.stacks 12).length
      (stackBits d.stacks) htp htg hstorage (hwidth 0) (hwidth 12)
  · refine ⟨hd, ?_, hstorage, guarded_core (parameterState a d) rf, ?_, ?_, ?_⟩
    · intro i
      exact (guarded_stack (parameterState a d) rf (parameterStacks i)
        (by change 64 ≤ 64 + i.val; omega)).trans (parameterState_stack a d i)
    · rw [guarded_large (parameterState a d) rf, hrf, h64, h76, hd.1, hd.2.2.2.2.1]
    · intro j hj
      exact (guarded_stack (parameterState a d) rf j (by omega)).trans
        (parameterState_high a d j hj)
    · intro j hj hl hv hpres
      exact (guarded_register (parameterState a d) rf j hj hl hv hpres).trans
        (parameterState_register a d j (by omega) hv hpres)

/-- An explicit quadratic bound in the unary universe size and its binary
input length. This is only an envelope for the source execution above. -/
theorem parameter_time_polynomial (U L : ℕ) :
    ParameterPreparationProgram.timeBound U L ≤ 2 ^ 40 * (U + L + 16) ^ 2 := by
  let D := U + L + 16
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hL : 2 ^ 12 * (L + 16) ≤ 4096 * D := by dsimp [D]; omega
  have hN : 6 * U + 6 ≤ 6 * D := by dsimp [D]; omega
  have hW : 2 ^ 12 * (L + 16) + 1 ≤ 4097 * D := by omega
  have hsq := Nat.mul_le_mul hL hL
  have hprod := Nat.mul_le_mul hN hW
  have hDsq : 1 ≤ D ^ 2 := by nlinarith
  dsimp [ParameterPreparationProgram.timeBound, ParameterScheduleProgram.timeBound]
  change 1000 * 12 * (2 ^ 12 * (L + 16)) ^ 2 + 1 +
    128 * (6 * U + 6) * (2 ^ 12 * (L + 16) + 1) + 2 ≤ 2 ^ 40 * D ^ 2
  norm_num at hL hW hsq hprod ⊢
  nlinarith

theorem bound_polynomial (U L : ℕ) :
    bound U L ≤ 2 ^ 46 * (U + L + 16) ^ 2 := by
  have ht := parameter_time_polynomial U L
  have hL : L + 10 ≤ U + L + 16 := by omega
  have hD : 1 ≤ U + L + 16 := by omega
  have hsq : U + L + 16 ≤ (U + L + 16) ^ 2 := by nlinarith
  dsimp [bound]
  norm_num at ht ⊢
  nlinarith

end Sudoku.OuterParameterStage
