import Sudoku.OuterPreprocessingPorts
import Sudoku.SubsetTargetProgram

/-!
# Measured generation of the shared small-target stream

This fixed command copies the two parameter counters into the support
generator, executes its finite instruction table, retains its output outside
the private core, and erases the complete core. Cleanup is charged only to
private core bits; retained input and parameter streams are preserved.
-/

namespace Sudoku.OuterTargetGeneration

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls OuterPreprocessingPorts

attribute [local simp] Port.input Port.temporary Port.targets Port.universeUnary
  Port.targetBudget Reg.value Reg.present

abbrev reg : Fin 10 → Fin 40 := registers (by decide)
abbrev stk : Fin 10 → Fin 160 := «stacks» (by decide)

abbrev prepare : Code := .seq (copy Port.universeUnary 8) (copy Port.targetBudget 9)
abbrev generate : Code := .call (ProgramLinking.liftProgram SubsetTargetProgram.generator reg stk)
abbrev capture : Code := copy 0 Port.targets
def command : Code := .seq prepare (.seq generate (.seq capture resetCore))
abbrev program := compiled command Port.input Port.targets

def prepared (a : Data) : Data :=
  RecoveryProgramStack.copyState Port.targetBudget 9 Reg.value Reg.present
    (RecoveryProgramStack.copyState Port.universeUnary 8 Reg.value Reg.present a)

noncomputable def generated (a : Data) (b : State 10 10) : Data :=
  embedState reg stk (prepared a) b

noncomputable def captured (a : Data) (b : State 10 10) : Data :=
  RecoveryProgramStack.copyState 0 Port.targets Reg.value Reg.present (generated a b)

noncomputable def result (a : Data) (b : State 10 10) : Data :=
  CallWorkspace.resetState Reg.value Reg.present coreStacks coreRegisters (captured a b)

def bound (U ell : ℕ) : ℕ :=
  1000 * (SubsetTargetProgram.sourceBound U (4 * ell) + U + 4 * ell + 2)

theorem empty_low (a : Data) (h : CoreEmpty a) (j : Fin 160) (hj : j.val < 64) :
    a.stacks j = [] := by
  have he : «stacks» (by decide) (⟨j.val, hj⟩ : Fin 64) = j := Fin.ext rfl
  simpa only [he] using h.1 ⟨j.val, hj⟩

theorem coreStack_mem_iff (j : Fin 160) : j ∈ coreStacks ↔ j.val < 64 := by
  simp only [coreStacks, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hj
    exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩

theorem coreRegister_mem_iff (j : Fin 40) : j ∈ coreRegisters ↔ j.val < 32 := by
  simp only [coreRegisters, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hj
    exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩

theorem stack_outside (j : Fin 160) (hj : 10 ≤ j.val) : ¬ ∃ i, stk i = j := by
  rintro ⟨i, he⟩
  have hv := congrArg Fin.val he
  change i.val = j.val at hv
  omega

theorem register_outside (j : Fin 40) (hj : 10 ≤ j.val) : ¬ ∃ i, reg i = j := by
  rintro ⟨i, he⟩
  have hv := congrArg Fin.val he
  change i.val = j.val at hv
  omega

theorem prepared_stack (a : Data) (hc : CoreEmpty a) (j : Fin 160) :
    (prepared a).stacks j =
      if j = 9 then a.stacks Port.targetBudget
      else if j = 8 then a.stacks Port.universeUnary else a.stacks j := by
  have h8 := empty_low a hc 8 (by decide)
  have h9 := empty_low a hc 9 (by decide)
  by_cases hj9 : j = 9 <;> by_cases hj8 : j = 8 <;>
    simp [prepared, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hj9, hj8, h8, h9]

theorem prepared_frame (a : Data) (hc : CoreEmpty a) (j : Fin 160) (hj : 10 ≤ j.val) :
    (prepared a).stacks j = a.stacks j := by
  have h9 : j ≠ (9 : Fin 160) := by intro he; subst j; omega
  have h8 : j ≠ (8 : Fin 160) := by intro he; subst j; omega
  simp only [prepared_stack a hc, if_neg h9, if_neg h8]

theorem prepared_eval (a : Data) (htmp : a.stacks Port.temporary = []) :
    Eval prepare
      ((7 * (a.stacks Port.universeUnary).length + 5) +
        (7 * (a.stacks Port.targetBudget).length + 5)) a (prepared a) := by
  have h1 := RecoveryProgramStack.copy_eval Port.universeUnary 8 Port.temporary
    Reg.value Reg.present (by decide) (by decide) (by decide) (by decide) a htmp
  have htmp1 : (RecoveryProgramStack.copyState Port.universeUnary 8 Reg.value Reg.present a).stacks
      Port.temporary = [] := by
    simpa [RecoveryProgramStack.copyState, StackRoutines.copyStacks] using htmp
  have h2 := RecoveryProgramStack.copy_eval Port.targetBudget 9 Port.temporary
    Reg.value Reg.present (by decide) (by decide) (by decide) (by decide) _ htmp1
  simpa only [prepare, prepared, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne (by decide : (Port.targetBudget : Fin 160) ≠ 8)] using h1.seq h2

theorem projected_stacks (a : Data) (hc : CoreEmpty a) (j : Fin 10) :
    (projectState reg stk (prepared a)).stacks j =
      if j = 9 then a.stacks Port.targetBudget
      else if j = 8 then a.stacks Port.universeUnary else [] := by
  change (prepared a).stacks (stk j) = _
  rw [prepared_stack a hc]
  have h9 : stk j = 9 ↔ j = 9 := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun i : Fin 160 => i.val) h)
    · rintro rfl; rfl
  have h8 : stk j = 8 ↔ j = 8 := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun i : Fin 160 => i.val) h)
    · rintro rfl; rfl
  simp only [h9, h8, empty_low a hc (stk j) (by change j.val < 64; omega)]

theorem projected_bits (a : Data) (hc : CoreEmpty a) :
    stackBits (projectState reg stk (prepared a)).stacks =
      (a.stacks Port.universeUnary).length + (a.stacks Port.targetBudget).length := by
  unfold stackBits
  simp_rw [projected_stacks a hc]
  simp [Fin.sum_univ_succ]

theorem generated_frame (a : Data) (hc : CoreEmpty a) (b : State 10 10)
    (j : Fin 160) (hj : 10 ≤ j.val) :
    (generated a b).stacks j = a.stacks j := by
  rw [generated, embedState_stack_frame reg stk (prepared a) b j (stack_outside j hj)]
  exact prepared_frame a hc j hj

theorem captured_core (a : Data) (hc : CoreEmpty a) (b : State 10 10)
    (j : Fin 160) (hj : j.val < 64) :
    ((captured a b).stacks j).length ≤ stackBits b.stacks := by
  have hn : j ≠ Port.targets := by intro he; subst j; norm_num at hj
  simp only [captured, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hn]
  by_cases h10 : j.val < 10
  · let k : Fin 10 := ⟨j.val, h10⟩
    have he : stk k = j := Fin.ext rfl
    rw [← he, generated, embedState_stack reg stk (prepared a) b (stacks_injective _) k]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le ((b.stacks i).length))
      (Finset.mem_univ k)
  · rw [generated_frame a hc b j (by omega), empty_low a hc j hj]
    simp

theorem reset_bound (a : Data) (hc : CoreEmpty a) (b : State 10 10) :
    CallWorkspace.clearTime Reg.value Reg.present coreStacks (captured a b) +
        coreRegisters.length ≤ 128 * stackBits b.stacks + 224 := by
  have hsum : (coreStacks.map (fun j => ((captured a b).stacks j).length)).sum ≤
      64 * stackBits b.stacks := by
    calc
      _ ≤ (coreStacks.map (fun _ => stackBits b.stacks)).sum := by
        apply List.sum_le_sum
        intro j hj
        exact captured_core a hc b j ((coreStack_mem_iff j).mp hj)
      _ = 64 * stackBits b.stacks := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        simp [coreStacks]
  have h := CallWorkspace.reset_time_le Reg.value Reg.present coreStacks coreRegisters (captured a b)
  have hls : coreStacks.length = 64 := by simp [coreStacks]
  have hlr : coreRegisters.length = 32 := by simp [coreRegisters]
  rw [hls, hlr] at h
  omega

theorem result_core (a : Data) (b : State 10 10) : CoreEmpty (result a b) := by
  constructor
  · intro i
    rw [result, CallWorkspace.reset_stack, if_pos]
    exact (coreStack_mem_iff _).mpr i.isLt
  · intro i
    apply CallWorkspace.reset_register
    exact (coreRegister_mem_iff _).mpr i.isLt

theorem result_stacks (a : Data) (hc : CoreEmpty a) (htarget : a.stacks Port.targets = [])
    (b : State 10 10) :
    (result a b).stacks = Function.update a.stacks Port.targets (b.stacks 0) := by
  funext j
  rw [result, CallWorkspace.reset_stack]
  by_cases hj : j.val < 64
  · rw [if_pos ((coreStack_mem_iff j).mpr hj)]
    have hn : j ≠ Port.targets := by intro he; subst j; norm_num at hj
    rw [Function.update_of_ne hn, empty_low a hc j hj]
  · rw [if_neg (fun h => hj ((coreStack_mem_iff j).mp h))]
    by_cases ht : j = Port.targets
    · subst j
      simp only [captured, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
        Function.update_self]
      rw [generated_frame a hc b Port.targets (by decide), htarget, List.append_nil]
      exact embedState_stack reg stk (prepared a) b (stacks_injective _) 0
    · simp only [captured, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
        Function.update_of_ne ht]
      exact generated_frame a hc b j (by omega)

theorem result_register_frame (a : Data) (b : State 10 10) (j : Fin 40)
    (hj : 32 ≤ j.val) (hv : j ≠ Reg.value) (hp : j ≠ Reg.present) :
    (result a b).regs j = a.regs j := by
  have hn : j ∉ coreRegisters := fun h => by
    have hlt := (coreRegister_mem_iff j).mp h
    omega
  simp only [result, CallWorkspace.resetState, RegisterResetProgram.cleared, if_neg hn]
  rw [CallWorkspace.clearedMany_register _ _ _ _ _ hv hp]
  simp only [captured, RecoveryProgramStack.copyState]
  rw [StackRoutines.readRegs_frame _ Reg.value Reg.present j none hv hp]
  rw [generated, embedState_register_frame reg stk (prepared a) b j
    (register_outside j (by omega))]
  simp only [prepared, RecoveryProgramStack.copyState]
  rw [StackRoutines.readRegs_frame _ Reg.value Reg.present j none hv hp,
    StackRoutines.readRegs_frame _ Reg.value Reg.present j none hv hp]

/-- All generator input preparation, output capture, and private-core
cleanup are actual fixed commands with charged source transitions. -/
theorem command_eval (U ell : ℕ) (a : Data) (hc : CoreEmpty a)
    (htmp : a.stacks Port.temporary = []) (htarget : a.stacks Port.targets = [])
    (hdepth : a.stacks Port.universeUnary = List.replicate U true)
    (hquota : a.stacks Port.targetBudget = false :: List.replicate (4 * ell) true) :
    ∃ (ss : List (Finset (Fin U))) (n : ℕ) (b : Data),
      ss.Nodup ∧ ss.toFinset = CanonicalEnumeration.targets Finset.univ 1 (4 * ell) ∧
      ss.length = SubsetTargetProgram.targetCount U (4 * ell) ∧
      Eval command n a b ∧ n + 1 ≤ bound U ell ∧ CoreEmpty b ∧
      b.stacks = Function.update a.stacks Port.targets
        (ProgramEncoding.encodeRecords (ss.map SqrtLog.Squarefree.encodeMask)) ∧
      (∀ j : Fin 40, 32 ≤ j.val → j ≠ Reg.value → j ≠ Reg.present → b.regs j = a.regs j) := by
  have hready : SqrtLog.SupportProgram.Init.Empty (a.stacks Port.targetBudget)
      (projectState reg stk (prepared a)) := by
    constructor
    · intro i hi8 hi9
      simp only [projected_stacks a hc, if_neg hi9, if_neg hi8]
    · simp only [projected_stacks a hc, ↓reduceIte]
  obtain ⟨localFinal, ss, hn, hs, hl, ho, _, t, ht, htrace⟩ :=
    SubsetTargetProgram.source_targets_of_state (projectState reg stk (prepared a))
      (a.stacks Port.targetBudget) U (4 * ell) hready
      (by simp [projected_stacks a hc, hdepth]) (by simp [hquota])
  have he1 := prepared_eval a htmp
  have he2 := eval_call_from_state SubsetTargetProgram.generator reg stk (prepared a)
    (registers_injective _) (stacks_injective _) htrace
  have htmp2 : (generated a localFinal).stacks Port.temporary = [] := by
    rw [generated_frame a hc localFinal Port.temporary (by decide), htmp]
  have he3 := RecoveryProgramStack.copy_eval 0 Port.targets Port.temporary Reg.value Reg.present
    (by decide) (by decide) (by decide) (by decide) (generated a localFinal) htmp2
  have he4 := CallWorkspace.reset_eval Reg.value Reg.present coreStacks coreRegisters
    (captured a localFinal)
  have hout0 : (generated a localFinal).stacks 0 = localFinal.stacks 0 :=
    embedState_stack reg stk (prepared a) localFinal (stacks_injective _) 0
  have hbits : stackBits localFinal.stacks ≤ U + (4 * ell + 1) + t := by
    have h := trace_dataBits SubsetTargetProgram.generator htrace
    change stackBits localFinal.stacks ≤ stackBits (projectState reg stk (prepared a)).stacks + t at h
    simpa [projected_bits a hc, hdepth, hquota] using h
  have houtlen : (localFinal.stacks 0).length ≤ stackBits localFinal.stacks :=
    Finset.single_le_sum (fun i _ => Nat.zero_le ((localFinal.stacks i).length))
      (Finset.mem_univ (0 : Fin 10))
  have hclean := reset_bound a hc localFinal
  simp only [Reg.value, Reg.present] at hclean
  let n := ((7 * (a.stacks Port.universeUnary).length + 5) +
    (7 * (a.stacks Port.targetBudget).length + 5)) +
    (t + ((7 * ((generated a localFinal).stacks 0).length + 5) +
      (CallWorkspace.clearTime Reg.value Reg.present coreStacks (captured a localFinal) +
        coreRegisters.length)))
  refine ⟨ss, n, result a localFinal, hn, hs, hl, he1.seq (he2.seq (he3.seq he4)), ?_,
    result_core a localFinal, ?_, result_register_frame a localFinal⟩
  · dsimp [n]
    rw [hdepth, hquota, hout0]
    simp only [List.length_replicate, List.length_cons]
    unfold bound
    omega
  · rw [result_stacks a hc htarget localFinal, ho]

theorem bound_le_polynomial (U ell : ℕ) :
    bound U ell ≤
      10000000 * (U + 4 * ell + SubsetTargetProgram.targetCount U (4 * ell) + 2) ^ 3 := by
  let Z := U + 4 * ell + SubsetTargetProgram.targetCount U (4 * ell) + 2
  have hZ : 0 < Z := by dsimp [Z]; omega
  have h1 : U + 1 ≤ Z := by dsimp [Z]; omega
  have h2 : U + 4 * ell + 2 ≤ Z := by dsimp [Z]; omega
  have h3 : SubsetTargetProgram.targetCount U (4 * ell) ≤ Z := by dsimp [Z]; omega
  have hp : SubsetTargetProgram.sourceBound U (4 * ell) ≤ 4000 * Z ^ 3 := by
    unfold SubsetTargetProgram.sourceBound
    calc
      _ ≤ 4000 * Z * Z * Z :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4000 h1) h2) h3
      _ = 4000 * Z ^ 3 := by ring
  have hZ3 : Z ≤ Z ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 3)
  change bound U ell ≤ 10000000 * Z ^ 3
  unfold bound
  omega

theorem mem_generated_iff (U ell : ℕ) (ss : List (Finset (Fin U)))
    (hs : ss.toFinset = CanonicalEnumeration.targets Finset.univ 1 (4 * ell))
    (s : Finset (Fin U)) : s ∈ ss ↔ s.card ≤ 4 * ell := by
  rw [← List.mem_toFinset, hs]
  simp only [CanonicalEnumeration.mem_targets, Finset.subset_univ, true_and, one_mul]

theorem program_runs (U ell : ℕ) (a : Data) (hc : CoreEmpty a)
    (htmp : a.stacks Port.temporary = []) (htarget : a.stacks Port.targets = [])
    (hdepth : a.stacks Port.universeUnary = List.replicate U true)
    (hquota : a.stacks Port.targetBudget = false :: List.replicate (4 * ell) true) :
    ∃ (ss : List (Finset (Fin U))) (b : Data),
      ss.Nodup ∧ ss.toFinset = CanonicalEnumeration.targets Finset.univ 1 (4 * ell) ∧
      ss.length = SubsetTargetProgram.targetCount U (4 * ell) ∧ CoreEmpty b ∧
      b.stacks = Function.update a.stacks Port.targets
        (ProgramEncoding.encodeRecords (ss.map SqrtLog.Squarefree.encodeMask)) ∧
      (∀ j : Fin 40, 32 ≤ j.val → j ≠ Reg.value → j ≠ Reg.present → b.regs j = a.regs j) ∧
      RunsIn program (bound U ell) (a.withPC (some program.entry)) (b.withPC none) := by
  obtain ⟨ss, n, b, hn, hs, hl, he, ht, hc, hst, hr⟩ :=
    command_eval U ell a hc htmp htarget hdepth hquota
  exact ⟨ss, b, hn, hs, hl, hc, hst, hr, n + 1, ht,
    compiled_halt_trace he Port.input Port.targets⟩

end Sudoku.OuterTargetGeneration
