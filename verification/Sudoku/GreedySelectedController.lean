import Sudoku.GreedyAllFingerprintsProgram
import Sudoku.GreedyRoundCorrectness

/-!
Actual empty-mask initialization and the framed single-fingerprint controller.
The loop contract is instantiated by `GreedyRoundCorrectness.round_eval`;
there is no premise supplying an execution of an unspecified round.
-/

namespace Sudoku.GreedySelectedController

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyRoundProgram GreedyRoundInvariant
open scoped BigOperators

/-- Ports which survive both the real round and the counter read. -/
def Kept (j : Fin 64) : Prop :=
  j ∉ workStacks ++ roundBuffers ∧ j ≠ Port.accepted ∧
    j ≠ Port.rejected ∧ j ≠ Port.fuel

def Frame (base a : Data) : Prop :=
  (∀ j, Kept j → a.stacks j = base.stacks j) ∧
  (∀ j : Fin 20, 10 ≤ j.val → j ≠ 18 → j ≠ 19 → a.regs j = base.regs j)

theorem frame_refl (a : GreedyRoundProgram.Data) : Frame a a := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem frame_trans {a b c : Data} (hab : Frame a b) (hbc : Frame b c) : Frame a c :=
  ⟨fun j hj => (hbc.1 j hj).trans (hab.1 j hj),
    fun j hj h18 h19 => (hbc.2 j hj h18 h19).trans (hab.2 j hj h18 h19)⟩

theorem read_frame (base a : Data) (h : Frame base a) : Frame base (readCounter a) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    exact (readCounter_stack a j hj.2.2.2).trans (h.1 j hj)
  · intro j hj h18 h19
    exact (readCounter_register a j h18 h19).trans (h.2 j hj h18 h19)

theorem result_frame {m : ℕ} (st : GreedyContainers.State (Fin m)) (a b : Data)
    (h : GreedyRoundCorrectness.Result st a b) : Frame a b := by
  refine ⟨?_, ?_⟩
  · intro j hj
    exact h.frame j hj.1 hj.2.1 hj.2.2.1
  · intro j hj _ _
    exact h.control j hj

/-- The preserved parser frame is carried as an invariant of the actual
runtime loop. It includes the growing output, unread source, and schedule. -/
theorem framed_roundSpec {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ) (base : Data) :
    SqrtLog.HashSelectProgram.RoundSpec loopPorts command
      (GreedyControllerProgram.next ground rows.toFinset ell d target)
      (fun st a => Boundary ground target rows ell d st B a ∧ Frame base a)
      (GreedyRoundBudget.roundBudget m rows.length B (ell*d)) := by
  constructor
  · intro st a ha
    exact ⟨read_preserves ground target rows ell d st B a ha.1, read_frame base a ha.2⟩
  · intro st a ha hp
    obtain ⟨n, b, hn', he, hr⟩ :=
      GreedyRoundCorrectness.round_eval ground target rows hn ell d hsmall st B a ha.1
    exact ⟨n, hn', b,
      ⟨GreedyRoundCorrectness.boundary_of_result ground target rows ell d st _ B a b ha.1 hr,
        frame_trans ha.2 (result_frame _ a b hr)⟩,
      hr.frame Port.fuel (by decide) (by decide) (by decide),
      (hr.control 19 (by decide)).trans hp, he⟩

theorem controller_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ)
    (st : GreedyContainers.State (Fin m)) (a : GreedyRoundProgram.Data)
    (ha : Boundary ground target rows ell d st B a) :
    ∃ n b, n ≤ (a.stacks Port.fuel).length *
        (GreedyRoundBudget.roundBudget m rows.length B (ell*d) + 2) + 3 ∧
      Eval (.call controller) n a b ∧
      Boundary ground target rows ell d
        (GreedyContainers.run ground rows.toFinset ell d target
          (a.stacks Port.fuel).length st).1 B b ∧
      b.stacks Port.fuel = [] ∧ Frame a b := by
  obtain ⟨n, hn', b, hb, hf, ht⟩ := GreedyControllerProgram.controller_trace
    loopPorts command Port.accepted ground rows.toFinset ell d target
    (fun st b => Boundary ground target rows ell d st B b ∧ Frame a b)
    (GreedyRoundBudget.roundBudget m rows.length B (ell*d))
    (framed_roundSpec ground target rows hn ell d hsmall B a)
    st (a.stacks Port.fuel) a ⟨ha, frame_refl a⟩ rfl
  exact ⟨n, b, hn', .call _ ht, hb.1, hf, hb.2⟩

namespace Initialization

open GreedyAllFingerprintsProgram.Native

/-- Persistent masters survive the physical initialization. -/
theorem stack_frame (a : GreedyRoundProgram.Data) (j : Fin 64) (hj : j ∉ inputScratch) :
    (initialized a).stacks j = a.stacks j := by
  have hA : j ≠ Port.accepted := by intro h; subst j; exact hj (by decide)
  have hR : j ≠ Port.rejected := by intro h; subst j; exact hj (by decide)
  have hF : j ≠ Port.fuel := by intro h; subst j; exact hj (by decide)
  have h0 : j ≠ 0 := by intro h; subst j; exact hj (by decide)
  have hw : j ∉ workStacks := by
    intro h
    exact hj (List.mem_append_left _ (List.mem_append_left _ h))
  rw [initialized, CallWorkspace.reset_stack, if_neg hw]
  simp only [afterFuel, Function.update_of_ne hF, Function.update_of_ne h0]
  change (preparedGround a).stacks j = _
  simp only [preparedGround, afterCopy, StackRoutines.copyStacks, Function.update_of_ne h0]
  rw [initializedMasks_frame a j hA hR, if_neg hj]

theorem stack_empty (a : GreedyRoundProgram.Data) (j : Fin 64) (hj : j ∈ workStacks ++ roundBuffers) :
    (initialized a).stacks j = [] := by
  by_cases hw : j ∈ workStacks
  · exact (CallWorkspace.reset_stack 0 1 workStacks workRegisters _ j).trans (if_pos hw)
  · have hb : j ∈ roundBuffers := (List.mem_append.mp hj).resolve_left hw
    have hA : j ≠ Port.accepted := by intro h; subst j; exact (by decide : Port.accepted ∉ roundBuffers) hb
    have hR : j ≠ Port.rejected := by intro h; subst j; exact (by decide : Port.rejected ∉ roundBuffers) hb
    have hF : j ≠ Port.fuel := by intro h; subst j; exact (by decide : Port.fuel ∉ roundBuffers) hb
    have h0 : j ≠ 0 := by intro h; subst j; exact (by decide : (0 : Fin 64) ∉ roundBuffers) hb
    have hin : j ∈ inputScratch := List.mem_append_left _ hj
    rw [initialized, CallWorkspace.reset_stack, if_neg hw]
    simp only [afterFuel, Function.update_of_ne hF, Function.update_of_ne h0]
    change (preparedGround a).stacks j = _
    simp only [preparedGround, afterCopy, StackRoutines.copyStacks, Function.update_of_ne h0]
    rw [initializedMasks_frame a j hA hR, if_pos hin]

theorem register_zero (a : GreedyRoundProgram.Data) (j : Fin 20) (hj : j ∈ workRegisters) :
    (initialized a).regs j = false :=
  CallWorkspace.reset_register 0 1 workStacks workRegisters _ j hj

theorem register_frame (a : GreedyRoundProgram.Data) (j : Fin 20) (hj : 10 ≤ j.val) :
    (initialized a).regs j = a.regs j := by
  have hzero : j ≠ 0 := by intro h; subst j; simp at hj
  have hone : j ≠ 1 := by intro h; subst j; simp at hj
  have hmem : j ∉ workRegisters := by
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    have hv := congrArg Fin.val he
    have hibound := i.isLt
    change i.val = j.val at hv
    omega
  simp only [initialized, CallWorkspace.resetState, RegisterResetProgram.cleared,
    hmem, ↓reduceIte]
  rw [CallWorkspace.clearedMany_register 0 1 workStacks _ j hzero hone]
  simp only [afterFuel]
  rw [StackRoutines.readRegs_frame _ 0 1 j _ hzero hone]
  simp only [preparedGround, afterCopy]
  rw [StackRoutines.readRegs_frame _ 0 1 j _ hzero hone]
  simp only [initializedMasks, afterCopy]
  rw [StackRoutines.readRegs_frame _ 0 1 j _ hzero hone,
    StackRoutines.readRegs_frame _ 0 1 j _ hzero hone]
  simp only [resetState, CallWorkspace.resetState, RegisterResetProgram.cleared,
    hmem, ↓reduceIte]
  exact CallWorkspace.clearedMany_register 0 1 inputScratch a j hzero hone

theorem framed (a : GreedyRoundProgram.Data) : Frame a (initialized a) := by
  refine ⟨?_, fun j hj _ _ => register_frame a j hj⟩
  intro j hj
  apply stack_frame a j
  intro hm
  rcases List.mem_append.mp hm with hwork | hmaster
  · exact hj.1 hwork
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmaster
    rcases hmaster with hA | hR | hF
    · exact hj.2.1 hA
    · exact hj.2.2.1 hR
    · exact hj.2.2.2 hF

theorem empty_mask (m : ℕ) :
    GreedyActiveProgram.mask (∅ : Finset (Fin m)) = List.replicate m false := by
  simp [GreedyActiveProgram.mask]

/-- Exact representation of the initial greedy state after the real erasure,
two empty-mask copies, ground-popcount, and final scratch reset. -/
theorem represented {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a : GreedyRoundProgram.Data)
    (hf : a.stacks Port.family = familyWire rows)
    (hg : a.stacks Port.ground = GreedyActiveProgram.mask ground)
    (ht : a.stacks Port.target = GreedyActiveProgram.mask target)
    (hk : a.stacks Port.threshold = Subexp.UnaryCompare.encode (ell*d))
    (hw : a.stacks GreedyAllFingerprintsProgram.Native.Port.width = List.replicate m false)
    (hc : a.stacks Port.copyScratch = []) :
    Represents ground target rows ell d GreedyContainers.initial (initialized a) := by
  refine ⟨(stack_frame a _ (by decide)).trans hf, ?_, ?_,
    (stack_frame a _ (by decide)).trans hg,
    (stack_frame a _ (by decide)).trans ht,
    (stack_frame a _ (by decide)).trans hk,
    stack_empty a, (stack_frame a _ (by decide)).trans hc, register_zero a⟩
  · simpa only [GreedyContainers.initial, empty_mask] using (initialized_masks_and_fuel a).1.trans hw
  · simpa only [GreedyContainers.initial, empty_mask] using (initialized_masks_and_fuel a).2.1.trans hw

/-- Initialization does not pay for untouched frame words. The bound follows
from its actual reset/copy/popcount traces; it is uniform across fingerprints. -/
theorem time_le (a : GreedyRoundProgram.Data) (hc : a.stacks Port.copyScratch = []) :
    initializeTime a ≤ 10000 * (stackBits a.stacks + 1) := by
  let B := stackBits a.stacks
  have hlen (j : Fin 64) : (a.stacks j).length ≤ B :=
    GreedyRoundFrame.stack_length_le a.stacks j
  have hsum := GreedyRoundFrame.list_lengths_le inputScratch a.stacks B hlen
  have hreset := CallWorkspace.reset_time_le (0 : Fin 20) 1 inputScratch workRegisters a
  have hslen : inputScratch.length = 25 := by decide
  have hrlen : workRegisters.length = 10 := by decide
  rw [hslen] at hsum
  rw [hslen, hrlen] at hreset
  have hreset' : CallWorkspace.clearTime 0 1 inputScratch a + workRegisters.length ≤
      50 * B + 85 := by rw [hrlen]; omega
  have hwidth : (a.stacks GreedyAllFingerprintsProgram.Native.Port.width).length ≤ B := hlen _
  have hground : ((initializedMasks a).stacks Port.ground).length ≤ B := by
    rw [initializedMasks_frame a _ (by decide) (by decide), if_neg (by decide)]
    exact hlen _
  have hword : ((preparedGround a).stacks 0).length ≤ B := by
    rw [preparedGround_word]
    exact hlen _
  have hcount : ((preparedGround a).stacks 0).count true ≤ B :=
    List.count_le_length.trans hword
  let prefixTime :=
    (CallWorkspace.clearTime 0 1 inputScratch a + workRegisters.length +
      14 * (a.stacks GreedyAllFingerprintsProgram.Native.Port.width).length + 10) +
    ((7 * ((initializedMasks a).stacks Port.ground).length + 5) +
    (3 * ((preparedGround a).stacks 0).length + ((preparedGround a).stacks 0).count true + 3))
  have htmp : (initializedMasks a).stacks Port.copyScratch = [] := by
    rw [initializedMasks_frame a _ (by decide) (by decide), if_neg (by decide)]
    exact hc
  have hfuel : (preparedGround a).stacks Port.fuel = [] := by
    simpa only [preparedGround, afterCopy, StackRoutines.copyStacks,
      Function.update_of_ne (by decide : Port.fuel ≠ (0 : Fin 64))] using
      (initialized_masks a).2.2
  have hprefix : Eval (.seq initializeMasks (.seq (copy Port.ground 0) fuelCall))
      prefixTime a (afterFuel (preparedGround a)) :=
    (initializeMasks_eval a hc).seq
      ((copy_eval Port.ground 0 (initializedMasks a) (by decide) (by decide)
        (by decide) htmp).seq
      (fuel_eval (preparedGround a) (by simp [preparedGround, afterCopy, readRegs])
        (by simp [preparedGround, afterCopy, readRegs]) hfuel))
  have hprefixTime : prefixTime ≤ 75 * B + 103 := by
    dsimp only [prefixTime]
    omega
  have hbits := eval_bits_le hprefix
  have hfinal := clearWork_time_le (afterFuel (preparedGround a))
  have htime : initializeTime a = prefixTime +
      (CallWorkspace.clearTime 0 1 workStacks (afterFuel (preparedGround a)) +
        workRegisters.length) := by
    unfold initializeTime
    dsimp only [prefixTime]
    omega
  rw [htime]
  change stackBits (afterFuel (preparedGround a)).stacks ≤ B + prefixTime at hbits
  change prefixTime +
    (CallWorkspace.clearTime 0 1 workStacks (afterFuel (preparedGround a)) +
      workRegisters.length) ≤ 10000 * (B + 1)
  omega

end Initialization

/-- The actual initialized controller implements precisely `execute`, whose
fuel is the cardinality of the current available ground set. -/
theorem initialized_controller_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : GreedyRoundProgram.Data)
    (hf : a.stacks Port.family = familyWire rows)
    (hg : a.stacks Port.ground = GreedyActiveProgram.mask ground)
    (ht : a.stacks Port.target = GreedyActiveProgram.mask target)
    (hk : a.stacks Port.threshold = Subexp.UnaryCompare.encode (ell*d))
    (hw : a.stacks GreedyAllFingerprintsProgram.Native.Port.width = List.replicate m false)
    (hc : a.stacks Port.copyScratch = []) :
    ∃ n b, n ≤ GreedyAllFingerprintsProgram.Native.initializeTime a +
        ground.card * (GreedyRoundBudget.roundBudget m rows.length
          (stackBits a.stacks + GreedyAllFingerprintsProgram.Native.initializeTime a) (ell*d) + 2) + 3 ∧
      Eval (.seq GreedyAllFingerprintsProgram.Native.initializeCommand (.call controller)) n a b ∧
      Boundary ground target rows ell d
        (GreedyContainers.execute ground rows.toFinset ell d target).1
        (stackBits a.stacks + GreedyAllFingerprintsProgram.Native.initializeTime a) b ∧
      b.stacks Port.fuel = [] ∧ Frame a b := by
  have hi := GreedyAllFingerprintsProgram.Native.initialize_eval a hc
  have hr := Initialization.represented ground target rows ell d a hf hg ht hk hw hc
  have hbits := eval_bits_le hi
  have hcard := GreedyAllFingerprintsProgram.Native.initialized_fuel_card ground a
    (show a.stacks Port.ground = PreprocessingBits.mask id ground from hg)
  obtain ⟨n, b, hn', he, hb, hz, hframe⟩ := controller_eval ground target rows hn ell d hsmall
    _ GreedyContainers.initial _ ⟨hr, hbits⟩
  rw [hcard] at hn' hb
  refine ⟨_, b, ?_, hi.seq he, hb, hz,
    frame_trans (Initialization.framed a) hframe⟩
  omega

end Sudoku.GreedySelectedController
