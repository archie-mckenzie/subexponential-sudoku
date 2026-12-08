import Sudoku.ParameterPreparationProgram
import Sudoku.GreedyThresholdProgram
import Sudoku.GreedyZeroMaskProgram
import Sudoku.GreedyUniformFallbackProgram
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-!
# Physical frontend handoff and greedy-parameter preparation

The frontend leaves binary universe size on 37, availability on 38, and its
instance mask on 39. Actual transfers move the first two words before the
parameter program reuses those ports. All overwritten parameter workspace is
physically erased. The fixed schedule call then computes the binary masters
and unary counters; one paid pop removes the unary-ell delimiter.
-/

namespace Sudoku.GreedyPreparationProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 20 64
abbrev Code := Cmd 20 64

namespace Port
abbrev frontendSize : Fin 64 := 37
abbrev frontendAvailable : Fin 64 := 38
abbrev instanceMask : Fin 64 := 39
abbrev ellBinary : Fin 64 := 42
abbrev degreeBinary : Fin 64 := 43
abbrev sizeBinary : Fin 64 := 44
abbrev fourEllBinary : Fin 64 := 45
abbrev ellUnary : Fin 64 := 46
abbrev available : Fin 64 := 51
abbrev threshold : Fin 64 := 53
abbrev temporary : Fin 64 := 62
abbrev width : Fin 64 := 63
end Port

attribute [local simp] Port.frontendSize Port.frontendAvailable Port.instanceMask
  Port.ellBinary Port.degreeBinary Port.sizeBinary Port.fourEllBinary Port.ellUnary
  Port.available Port.threshold Port.temporary Port.width

def registers {n : ℕ} (hn : n ≤ 20) (i : Fin n) : Fin 20 := i.castLE hn

theorem registers_injective {n : ℕ} (hn : n ≤ 20) : Function.Injective (registers hn) := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 20 => i.val) h)

def parameterStacks : Fin 25 → Fin 64 :=
  ![44, 17, 18, 19, 20, 21, 42, 23, 24, 25, 43, 27, 45,
    29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 46, 40]

theorem parameterStacks_injective : Function.Injective parameterStacks := by decide

def parameterWork : List (Fin 64) :=
  ((List.finRange 25).filter (fun i => decide (i ≠ 0))).map parameterStacks

def parameterRegisters : List (Fin 20) := (List.finRange 8).map (registers (by decide))

abbrev resetParameterWork : Code := CallWorkspace.reset 0 1 parameterWork parameterRegisters
def parameterReset (a : Data) : Data := CallWorkspace.resetState 0 1 parameterWork parameterRegisters a

abbrev resetDestinations : Code := CallWorkspace.reset 0 1
  [Port.sizeBinary, Port.available, Port.temporary] parameterRegisters

def destinationReset (a : Data) : Data := CallWorkspace.resetState 0 1
  [Port.sizeBinary, Port.available, Port.temporary] parameterRegisters a

/-- Two actual transfers preserve the bit order while emptying the old
source. This is used rather than leaving old input words in schedule scratch. -/
abbrev move (source destination : Fin 64) : Code :=
  .seq (.call (StackRoutines.transferProgram source Port.temporary 0 1))
    (.call (StackRoutines.transferProgram Port.temporary destination 0 1))

def moved (source destination : Fin 64) (a : Data) : Data :=
  ⟨readRegs a.regs 0 1 none, Function.update (Function.update a.stacks source []) destination
    (a.stacks source ++ a.stacks destination)⟩

theorem move_eval (source destination : Fin 64) (a : Data)
    (hsd : source ≠ destination) (hst : source ≠ Port.temporary)
    (htd : Port.temporary ≠ destination) (htmp : a.stacks Port.temporary = []) :
    Eval (move source destination) (6 * (a.stacks source).length + 6) a (moved source destination a) := by
  have h₁ := transfer_eval a source Port.temporary 0 1 hst (by decide)
  have h₂ := transfer_eval (afterTransfer a source Port.temporary 0 1)
    Port.temporary destination 0 1 htd (by decide)
  have he : afterTransfer (afterTransfer a source Port.temporary 0 1) Port.temporary destination 0 1 =
      moved source destination a := by
    apply state_ext
    · simp [afterTransfer, moved, StackRoutines.readRegs_reset]
    · funext j
      by_cases hs : j = source <;> by_cases hd : j = destination <;>
        by_cases ht : j = Port.temporary <;> subst_vars <;>
        simp_all [afterTransfer, moved, StackRoutines.transferStacks, List.reverse_append]
  have h := h₁.seq h₂
  rw [he] at h
  have hl : ((afterTransfer a source Port.temporary 0 1).stacks Port.temporary).length =
      (a.stacks source).length := by simp [afterTransfer, StackRoutines.transferStacks, htmp]
  rw [hl] at h
  have hc : (3 * (a.stacks source).length + 3) + (3 * (a.stacks source).length + 3) =
      6 * (a.stacks source).length + 6 := by omega
  rwa [hc] at h

abbrev handoff : Code := .seq resetDestinations
  (.seq (move Port.frontendAvailable Port.available) (move Port.frontendSize Port.sizeBinary))

def handedOff (a : Data) : Data :=
  moved Port.frontendSize Port.sizeBinary
    (moved Port.frontendAvailable Port.available (destinationReset a))

def handoffTime (a : Data) : ℕ :=
  CallWorkspace.clearTime 0 1 [Port.sizeBinary, Port.available, Port.temporary] a +
    parameterRegisters.length +
    (6 * (a.stacks Port.frontendAvailable).length + 6) +
    (6 * (a.stacks Port.frontendSize).length + 6)

theorem handoff_eval (a : Data) : Eval handoff (handoffTime a) a (handedOff a) := by
  let a₀ := destinationReset a
  let a₁ := moved Port.frontendAvailable Port.available a₀
  have hreset := CallWorkspace.reset_eval 0 1 [Port.sizeBinary, Port.available, Port.temporary]
    parameterRegisters a
  have ht₀ : a₀.stacks Port.temporary = [] := by
    simp [a₀, destinationReset, CallWorkspace.reset_stack]
  have ht₁ : a₁.stacks Port.temporary = [] := by
    simpa [a₁, moved] using ht₀
  have ha₀ : a₀.stacks Port.frontendAvailable = a.stacks Port.frontendAvailable := by
    simp [a₀, destinationReset, CallWorkspace.reset_stack]
  have hn₁ : a₁.stacks Port.frontendSize = a.stacks Port.frontendSize := by
    simp [a₁, moved, a₀, destinationReset, CallWorkspace.reset_stack]
  have h₁ := move_eval Port.frontendAvailable Port.available a₀
    (by decide) (by decide) (by decide) ht₀
  have h₂ := move_eval Port.frontendSize Port.sizeBinary a₁
    (by decide) (by decide) (by decide) ht₁
  have h := hreset.seq (h₁.seq h₂)
  simp only [ha₀, hn₁] at h
  simpa only [handoff, handedOff, a₁, a₀, destinationReset, handoffTime,
    Nat.add_assoc] using h

theorem handoff_values (a : Data) :
    (handedOff a).stacks Port.sizeBinary = a.stacks Port.frontendSize ∧
    (handedOff a).stacks Port.available = a.stacks Port.frontendAvailable ∧
    (handedOff a).stacks Port.frontendSize = [] ∧
    (handedOff a).stacks Port.frontendAvailable = [] ∧
    (handedOff a).stacks Port.instanceMask = a.stacks Port.instanceMask := by
  simp [handedOff, moved, destinationReset, CallWorkspace.reset_stack]

def Ready (a : Data) : Prop :=
  (∀ i : Fin 8, a.regs (registers (by decide) i) = false) ∧
    (∀ i : Fin 25, i ≠ 0 → a.stacks (parameterStacks i) = [])

theorem parameterReset_ready (a : Data) : Ready (parameterReset a) := by
  constructor
  · intro i
    apply CallWorkspace.reset_register
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  · intro i hi
    rw [parameterReset, CallWorkspace.reset_stack, if_pos]
    exact List.mem_map.mpr ⟨i, by simp [hi], rfl⟩

theorem parameterReset_size (a : Data) :
    (parameterReset a).stacks Port.sizeBinary = a.stacks Port.sizeBinary := by
  rw [parameterReset, CallWorkspace.reset_stack, if_neg (by decide)]

abbrev parameterCall : Code := .call (ProgramLinking.liftProgram ParameterPreparationProgram.program
  (registers (by decide)) parameterStacks)

theorem parameterCall_eval (a : Data) (ha : Ready a) :
    ∃ time ≤ ParameterPreparationProgram.timeBound
        (BinaryArithmetic.toNat (a.stacks Port.sizeBinary)) (a.stacks Port.sizeBinary).length,
      ∃ d : ParameterPreparationProgram.Data,
      Eval parameterCall time a (embedState (registers (by decide)) parameterStacks a d) ∧
      ParameterPreparationProgram.Result (BinaryArithmetic.toNat (a.stacks Port.sizeBinary)) d := by
  obtain ⟨d, ⟨time, htime, ht⟩, hd⟩ := ParameterPreparationProgram.source_correct (a.stacks Port.sizeBinary)
  have hproject : projectState (registers (n := 8) (by decide)) parameterStacks a =
      StructuredProgram.ioState (0 : Fin 25) (a.stacks Port.sizeBinary) := by
    apply state_ext
    · funext i
      exact ha.1 i
    · funext i
      by_cases hi : i = 0
      · subst i
        rfl
      · simpa [projectState, StructuredProgram.ioState, hi] using ha.2 i hi
  have ht' : Trace ParameterPreparationProgram.program time
      ((projectState (registers (by decide)) parameterStacks a).withPC
        (some ParameterPreparationProgram.program.entry)) (d.withPC none) := by
    rw [hproject]
    exact ht
  exact ⟨time, htime, d, eval_call_from_state ParameterPreparationProgram.program
    (registers (by decide)) parameterStacks a (registers_injective (by decide))
    parameterStacks_injective ht', hd⟩

abbrev popEll : Code := .base (.atom (.pop Port.ellUnary 0 1))
def poppedEll (a : Data) : Data := (StructuredProgram.Atom.pop Port.ellUnary 0 1).eval a

theorem popEll_eval (a : Data) : Eval popEll 1 a (poppedEll a) := .base (.atom _ _)

theorem poppedEll_value (frame : Data) (n : ℕ) (d : ParameterPreparationProgram.Data)
    (hd : ParameterPreparationProgram.Result n d) :
    (poppedEll (embedState (registers (by decide)) parameterStacks frame d)).stacks Port.ellUnary =
      List.replicate (ComputableContainerSchedule.fingerprintLimit n) true := by
  have hword := embedState_stack (registers (by decide)) parameterStacks frame d parameterStacks_injective 23
  have h23 := hd.2.2.2.2.2.2.1
  change (embedState (registers (by decide)) parameterStacks frame d).stacks Port.ellUnary = _ at hword
  rw [h23] at hword
  simp [poppedEll, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, hword]

abbrev parameters : Code := .seq handoff
  (.seq resetParameterWork (.seq parameterCall popEll))

/-- The schedule starts from the actual moved frontend word. All handoff,
scratch erasure, schedule computation, and delimiter removal are paid. -/
theorem parameters_eval (a : Data) :
    ∃ time ≤ handoffTime a +
        (CallWorkspace.clearTime 0 1 parameterWork (handedOff a) + parameterRegisters.length) +
        ParameterPreparationProgram.timeBound (BinaryArithmetic.toNat (a.stacks Port.frontendSize))
          (a.stacks Port.frontendSize).length + 1,
      ∃ d : ParameterPreparationProgram.Data,
      Eval parameters time a
        (poppedEll (embedState (registers (by decide)) parameterStacks (parameterReset (handedOff a)) d)) ∧
      ParameterPreparationProgram.Result (BinaryArithmetic.toNat (a.stacks Port.frontendSize)) d := by
  let b := parameterReset (handedOff a)
  have hn : b.stacks Port.sizeBinary = a.stacks Port.frontendSize :=
    (parameterReset_size (handedOff a)).trans (handoff_values a).1
  obtain ⟨time, htime, d, he, hd⟩ := parameterCall_eval b (parameterReset_ready _)
  have hr := CallWorkspace.reset_eval 0 1 parameterWork parameterRegisters (handedOff a)
  have hp := popEll_eval (embedState (registers (by decide)) parameterStacks b d)
  refine ⟨_, ?_, d, (handoff_eval a).seq (hr.seq (he.seq hp)), ?_⟩
  · rw [hn] at htime
    omega
  · simpa only [hn] using hd

theorem poppedEll_stack_frame (a : Data) (j : Fin 64) (hj : j ≠ Port.ellUnary) :
    (poppedEll a).stacks j = a.stacks j := by
  simp [poppedEll, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, hj]

noncomputable def parameterOutput (a : Data) (d : ParameterPreparationProgram.Data) : Data :=
  poppedEll (embedState (registers (by decide)) parameterStacks (parameterReset (handedOff a)) d)

theorem parameterOutput_stack (a : Data) (d : ParameterPreparationProgram.Data)
    (i : Fin 25) (hi : i ≠ 23) :
    (parameterOutput a d).stacks (parameterStacks i) = d.stacks i := by
  have hp : parameterStacks i ≠ Port.ellUnary := by
    intro h
    exact hi (parameterStacks_injective h)
  exact (poppedEll_stack_frame _ _ hp).trans
    (embedState_stack (registers (by decide)) parameterStacks _ d parameterStacks_injective i)

theorem parameterOutput_available (a : Data) (d : ParameterPreparationProgram.Data) :
    (parameterOutput a d).stacks Port.available = a.stacks Port.frontendAvailable := by
  rw [parameterOutput, poppedEll_stack_frame _ _ (by decide),
    embedState_stack_frame (registers (by decide)) parameterStacks _ d Port.available (by decide)]
  rw [parameterReset, CallWorkspace.reset_stack,
    if_neg (show Port.available ∉ parameterWork from by decide)]
  exact (handoff_values a).2.1

theorem parameterOutput_instance (a : Data) (d : ParameterPreparationProgram.Data) :
    (parameterOutput a d).stacks Port.instanceMask = a.stacks Port.instanceMask := by
  rw [parameterOutput, poppedEll_stack_frame _ _ (by decide),
    embedState_stack_frame (registers (by decide)) parameterStacks _ d Port.instanceMask (by decide)]
  rw [parameterReset, CallWorkspace.reset_stack,
    if_neg (show Port.instanceMask ∉ parameterWork from by decide)]
  exact (handoff_values a).2.2.2.2

theorem parameterOutput_temporary (a : Data) (d : ParameterPreparationProgram.Data) :
    (parameterOutput a d).stacks Port.temporary = [] := by
  rw [parameterOutput, poppedEll_stack_frame _ _ (by decide),
    embedState_stack_frame (registers (by decide)) parameterStacks _ d Port.temporary (by decide)]
  rw [parameterReset, CallWorkspace.reset_stack,
    if_neg (show Port.temporary ∉ parameterWork from by decide)]
  simp [handedOff, moved, destinationReset, CallWorkspace.reset_stack]

structure ParameterMasters (a b : Data) : Prop where
  size : BinaryArithmetic.toNat (b.stacks Port.sizeBinary) =
    BinaryArithmetic.toNat (a.stacks Port.frontendSize)
  ell : BinaryArithmetic.toNat (b.stacks Port.ellBinary) =
    ComputableContainerSchedule.fingerprintLimit (BinaryArithmetic.toNat (a.stacks Port.frontendSize))
  degree : BinaryArithmetic.toNat (b.stacks Port.degreeBinary) =
    ComputableContainerSchedule.degree (BinaryArithmetic.toNat (a.stacks Port.frontendSize))
  fourEll : BinaryArithmetic.toNat (b.stacks Port.fourEllBinary) =
    4 * ComputableContainerSchedule.fingerprintLimit (BinaryArithmetic.toNat (a.stacks Port.frontendSize))
  unaryEll : b.stacks Port.ellUnary = List.replicate
    (ComputableContainerSchedule.fingerprintLimit (BinaryArithmetic.toNat (a.stacks Port.frontendSize))) true
  available : b.stacks Port.available = a.stacks Port.frontendAvailable
  instanceMask : b.stacks Port.instanceMask = a.stacks Port.instanceMask
  temporary : b.stacks Port.temporary = []

theorem parameterOutput_masters (a : Data) (d : ParameterPreparationProgram.Data)
    (hd : ParameterPreparationProgram.Result (BinaryArithmetic.toNat (a.stacks Port.frontendSize)) d) :
    ParameterMasters a (parameterOutput a d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, parameterOutput_available a d,
    parameterOutput_instance a d, parameterOutput_temporary a d⟩
  · rw [show Port.sizeBinary = parameterStacks 0 from rfl,
      parameterOutput_stack a d 0 (by decide)]
    exact hd.1
  · rw [show Port.ellBinary = parameterStacks 6 from rfl,
      parameterOutput_stack a d 6 (by decide)]
    exact hd.2.2.1
  · rw [show Port.degreeBinary = parameterStacks 10 from rfl,
      parameterOutput_stack a d 10 (by decide)]
    exact hd.2.2.2.1
  · rw [show Port.fourEllBinary = parameterStacks 12 from rfl,
      parameterOutput_stack a d 12 (by decide)]
    exact hd.2.2.2.2.1
  · exact poppedEll_value _ _ d hd

def parametersBudget (a : Data) : ℕ :=
  handoffTime a +
    (CallWorkspace.clearTime 0 1 parameterWork (handedOff a) + parameterRegisters.length) +
    ParameterPreparationProgram.timeBound (BinaryArithmetic.toNat (a.stacks Port.frontendSize))
      (a.stacks Port.frontendSize).length + 1

theorem parameters_masters_eval (a : Data) :
    ∃ time ≤ parametersBudget a, ∃ b : Data,
      Eval parameters time a b ∧ ParameterMasters a b := by
  obtain ⟨time, ht, d, he, hd⟩ := parameters_eval a
  exact ⟨time, ht, parameterOutput a d, he, parameterOutput_masters a d hd⟩

def thresholdStacks : Fin 8 → Fin 64 := ![Port.ellBinary, Port.degreeBinary, Port.threshold, 0, 1, 2, 3, 4]
def widthStacks : Fin 2 → Fin 64 := ![0, Port.width]

theorem thresholdStacks_injective : Function.Injective thresholdStacks := by decide
theorem widthStacks_injective : Function.Injective widthStacks := by decide

abbrev thresholdCall : Code := .call (ProgramLinking.liftProgram GreedyThresholdProgram.program
  (registers (by decide)) thresholdStacks)

abbrev widthCall : Code := .call (ProgramLinking.liftProgram GreedyZeroMaskProgram.program
  (registers (by decide)) widthStacks)

def thresholdWork : List (Fin 64) :=
  GreedyUniformFallbackProgram.workStacks ++ [Port.threshold, Port.width, Port.temporary]

abbrev prepareThresholdWidth : Code :=
  .seq (CallWorkspace.reset 0 1 thresholdWork GreedyUniformFallbackProgram.workRegisters)
    (.seq thresholdCall (.seq GreedyUniformFallbackProgram.reset
      (.seq (GreedyUniformFallbackProgram.copy Port.available 0)
        (.seq widthCall GreedyUniformFallbackProgram.reset))))

/-- The lifted arithmetic call changes exactly the threshold stack. Its
five local work stacks are supplied empty and are returned empty. -/
theorem thresholdCall_eval (a : Data)
    (ha : ∀ i : Fin 8, 2 ≤ i.val → a.stacks (thresholdStacks i) = []) :
    ∃ time ≤ GreedyThresholdProgram.budget
        (a.stacks Port.ellBinary) (a.stacks Port.degreeBinary) + 1,
      ∃ b : Data, Eval thresholdCall time a b ∧
      b.stacks = Function.update a.stacks Port.threshold
        (List.replicate (BinaryArithmetic.toNat (a.stacks Port.ellBinary) *
          BinaryArithmetic.toNat (a.stacks Port.degreeBinary)) false) ∧
      (∀ j : Fin 20, 8 ≤ j.val → b.regs j = a.regs j) := by
  let reg : Fin 8 → Fin 20 := registers (by decide)
  obtain ⟨e, ⟨time, htime, ht⟩, he0, he1, he2, hework⟩ :=
    GreedyThresholdProgram.threshold_runs (a.regs ∘ reg)
      (a.stacks Port.ellBinary) (a.stacks Port.degreeBinary)
  have hproject : projectState reg thresholdStacks a =
      GreedyThresholdProgram.data (a.regs ∘ reg)
        (a.stacks Port.ellBinary) (a.stacks Port.degreeBinary) [] := by
    apply state_ext
    · rfl
    · funext i
      fin_cases i
      · rfl
      · rfl
      · exact ha 2 (by decide)
      · exact ha 3 (by decide)
      · exact ha 4 (by decide)
      · exact ha 5 (by decide)
      · exact ha 6 (by decide)
      · exact ha 7 (by decide)
  have ht' : Trace GreedyThresholdProgram.program time
      ((projectState reg thresholdStacks a).withPC
        (some GreedyThresholdProgram.program.entry)) (e.withPC none) := by
    rw [hproject]
    exact ht
  let b := embedState reg thresholdStacks a e
  refine ⟨time, htime, b, eval_call_from_state GreedyThresholdProgram.program
    reg thresholdStacks a (registers_injective (by decide)) thresholdStacks_injective ht', ?_, ?_⟩
  · funext j
    by_cases hj : ∃ i, thresholdStacks i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [show b.stacks (thresholdStacks i) = e.stacks i from
        embedState_stack reg thresholdStacks a e thresholdStacks_injective i]
      fin_cases i
      · simpa [thresholdStacks] using he0
      · simpa [thresholdStacks] using he1
      · simpa [thresholdStacks] using he2
      · simpa [thresholdStacks] using (hework 3 (by decide)).trans (ha 3 (by decide)).symm
      · simpa [thresholdStacks] using (hework 4 (by decide)).trans (ha 4 (by decide)).symm
      · simpa [thresholdStacks] using (hework 5 (by decide)).trans (ha 5 (by decide)).symm
      · simpa [thresholdStacks] using (hework 6 (by decide)).trans (ha 6 (by decide)).symm
      · simpa [thresholdStacks] using (hework 7 (by decide)).trans (ha 7 (by decide)).symm
    · rw [show b.stacks j = a.stacks j from
        embedState_stack_frame reg thresholdStacks a e j hj]
      have hjt : j ≠ Port.threshold := by
        intro h
        exact hj ⟨2, h.symm⟩
      simp [hjt]
  · intro j hj
    apply embedState_register_frame reg thresholdStacks a e j
    rintro ⟨i, hi⟩
    have hv : i.val = j.val := congrArg Fin.val hi
    have hi8 := i.isLt
    change i.val = j.val at hv
    omega

/-- Scanning the preserved available mask produces the empty-state width
word by actual bit pushes. This call consumes its scratch copy on port 0. -/
theorem widthCall_eval (a : Data) :
    ∃ b : Data, Eval widthCall (4 * (a.stacks 0).length + 3) a b ∧
      b.stacks = Function.update (Function.update a.stacks 0 []) Port.width
        (List.replicate (a.stacks 0).length false ++ a.stacks Port.width) ∧
      (∀ j : Fin 20, 2 ≤ j.val → b.regs j = a.regs j) := by
  let reg : Fin 2 → Fin 20 := registers (by decide)
  let e := GreedyZeroMaskProgram.data false false []
    (List.replicate (a.stacks 0).length false ++ a.stacks Port.width)
  have hproject : projectState reg widthStacks a =
      GreedyZeroMaskProgram.data (a.regs 0) (a.regs 1)
        (a.stacks 0) (a.stacks Port.width) := by
    apply state_ext
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  have ht : Trace GreedyZeroMaskProgram.program (4 * (a.stacks 0).length + 3)
      ((projectState reg widthStacks a).withPC
        (some GreedyZeroMaskProgram.program.entry)) (e.withPC none) := by
    rw [hproject]
    exact GreedyZeroMaskProgram.zero_trace (a.stacks 0) (a.stacks Port.width)
      (a.regs 0) (a.regs 1)
  let b := embedState reg widthStacks a e
  refine ⟨b, eval_call_from_state GreedyZeroMaskProgram.program reg widthStacks a
    (registers_injective (by decide)) widthStacks_injective ht, ?_, ?_⟩
  · funext j
    by_cases hj : ∃ i, widthStacks i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [show b.stacks (widthStacks i) = e.stacks i from
        embedState_stack reg widthStacks a e widthStacks_injective i]
      fin_cases i <;> simp [e, GreedyZeroMaskProgram.data, widthStacks]
    · rw [show b.stacks j = a.stacks j from
        embedState_stack_frame reg widthStacks a e j hj]
      have hj0 : j ≠ 0 := by intro h; exact hj ⟨0, h.symm⟩
      have hjw : j ≠ Port.width := by intro h; exact hj ⟨1, h.symm⟩
      simp [hj0, hjw]
  · intro j hj
    apply embedState_register_frame reg widthStacks a e j
    rintro ⟨i, hi⟩
    have hv : i.val = j.val := congrArg Fin.val hi
    have hi2 := i.isLt
    change i.val = j.val at hv
    omega

def workReset (a : Data) : Data := CallWorkspace.resetState 0 1
  GreedyUniformFallbackProgram.workStacks GreedyUniformFallbackProgram.workRegisters a

def thresholdReset (a : Data) : Data := CallWorkspace.resetState 0 1
  thresholdWork GreedyUniformFallbackProgram.workRegisters a

def WorkEmpty (a : Data) : Prop :=
  ∀ j ∈ GreedyUniformFallbackProgram.workStacks, a.stacks j = []

theorem workReset_empty (a : Data) : WorkEmpty (workReset a) := by
  intro j hj
  simp [workReset, CallWorkspace.reset_stack, hj]

theorem workReset_frame (a : Data) (j : Fin 64)
    (hj : j ∉ GreedyUniformFallbackProgram.workStacks) :
    (workReset a).stacks j = a.stacks j := by
  simp [workReset, CallWorkspace.reset_stack, hj]

theorem reset_control (ports : List (Fin 64)) (a : Data) (j : Fin 20)
    (hj : 10 ≤ j.val) :
    (CallWorkspace.resetState 0 1 ports GreedyUniformFallbackProgram.workRegisters a).regs j =
      a.regs j := by
  have hj0 : j ≠ 0 := by intro h; subst j; simp at hj
  have hj1 : j ≠ 1 := by intro h; subst j; simp at hj
  have hjwork : j ∉ GreedyUniformFallbackProgram.workRegisters := by
    intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    have hv : i.val = j.val := congrArg Fin.val hi
    have hi10 := i.isLt
    change i.val = j.val at hv
    omega
  simp only [CallWorkspace.resetState, RegisterResetProgram.cleared, if_neg hjwork]
  exact CallWorkspace.clearedMany_register 0 1 ports a j hj0 hj1

theorem clean_reset_time_le (a : Data) (ha : WorkEmpty a) :
    CallWorkspace.clearTime 0 1 GreedyUniformFallbackProgram.workStacks a +
      GreedyUniformFallbackProgram.workRegisters.length ≤ 58 := by
  have hz : ∀ ports : List (Fin 64),
      (∀ j ∈ ports, a.stacks j = []) →
      (ports.map (fun j => (a.stacks j).length)).sum = 0 := by
    intro ports
    induction ports with
    | nil => simp
    | cons j ports ih =>
      intro h
      have hj := h j (by simp)
      have hp : ∀ i ∈ ports, a.stacks i = [] := fun i hi => h i (by simp [hi])
      simp [hj, ih hp]
  have h := CallWorkspace.reset_time_le 0 1 GreedyUniformFallbackProgram.workStacks
    GreedyUniformFallbackProgram.workRegisters a
  rw [hz _ ha] at h
  simpa [GreedyUniformFallbackProgram.workStacks,
    GreedyUniformFallbackProgram.workRegisters] using h

/-- A value-sized threshold conversion is polynomial for the schedule
product. The remaining preparation is linear in the available-mask width
and in the actual dirty workspace that must first be erased. -/
def preparationBudget (a : Data) : ℕ :=
  2 * (thresholdWork.map (fun j => (a.stacks j).length)).sum +
    GreedyThresholdProgram.budget (a.stacks Port.ellBinary) (a.stacks Port.degreeBinary) +
    11 * (a.stacks Port.available).length + 200

structure Prepared (a b : Data) : Prop where
  threshold : b.stacks Port.threshold = List.replicate
    (BinaryArithmetic.toNat (a.stacks Port.ellBinary) *
      BinaryArithmetic.toNat (a.stacks Port.degreeBinary)) false
  width : b.stacks Port.width = List.replicate (a.stacks Port.available).length false
  work : WorkEmpty b
  temporary : b.stacks Port.temporary = []
  frame : ∀ j : Fin 64, j ∉ thresholdWork → b.stacks j = a.stacks j
  registers : ∀ j ∈ GreedyUniformFallbackProgram.workRegisters, b.regs j = false
  control : ∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j

/-- Complete execution of both parameter-dependent preparation routines.
The inputs are the actual binary schedule words and actual availability
mask. No unary product or width word is supplied as advice. -/
theorem prepareThresholdWidth_eval (a : Data) :
    ∃ time ≤ preparationBudget a, ∃ b : Data,
      Eval prepareThresholdWidth time a b ∧ Prepared a b := by
  let a₀ := thresholdReset a
  have hreset₀ := CallWorkspace.reset_eval 0 1 thresholdWork
    GreedyUniformFallbackProgram.workRegisters a
  have hready : ∀ i : Fin 8, 2 ≤ i.val → a₀.stacks (thresholdStacks i) = [] := by
    intro i hi
    have hm : thresholdStacks i ∈ thresholdWork := by
      exact (show ∀ i : Fin 8, 2 ≤ i.val → thresholdStacks i ∈ thresholdWork from by decide) i hi
    simp [a₀, thresholdReset, CallWorkspace.reset_stack, hm]
  have h₀ell : a₀.stacks Port.ellBinary = a.stacks Port.ellBinary := by
    simp [a₀, thresholdReset, CallWorkspace.reset_stack,
      show Port.ellBinary ∉ thresholdWork from by decide]
  have h₀degree : a₀.stacks Port.degreeBinary = a.stacks Port.degreeBinary := by
    simp [a₀, thresholdReset, CallWorkspace.reset_stack,
      show Port.degreeBinary ∉ thresholdWork from by decide]
  obtain ⟨t, ht, a₁, hthreshold, hs₁, hr₁⟩ := thresholdCall_eval a₀ hready
  let a₂ := workReset a₁
  have hreset₂ := CallWorkspace.reset_eval 0 1 GreedyUniformFallbackProgram.workStacks
    GreedyUniformFallbackProgram.workRegisters a₁
  have h₁empty : WorkEmpty a₁ := by
    intro j hj
    have hjt : j ≠ Port.threshold := by
      intro h; subst j
      exact (show Port.threshold ∉ GreedyUniformFallbackProgram.workStacks from by decide) hj
    have hm : j ∈ thresholdWork := List.mem_append_left _ hj
    rw [hs₁]
    simp [hjt, a₀, thresholdReset, CallWorkspace.reset_stack, hm]
  have h₂empty : WorkEmpty a₂ := workReset_empty a₁
  have h₂available : a₂.stacks Port.available = a.stacks Port.available := by
    rw [workReset_frame a₁ Port.available (by decide), hs₁]
    simp [a₀, thresholdReset, CallWorkspace.reset_stack,
      show Port.available ∉ thresholdWork from by decide]
  have h₂temporary : a₂.stacks Port.temporary = [] := by
    rw [workReset_frame a₁ Port.temporary (by decide), hs₁]
    simp [a₀, thresholdReset, CallWorkspace.reset_stack,
      show Port.temporary ∈ thresholdWork from by decide]
  have h₂width : a₂.stacks Port.width = [] := by
    rw [workReset_frame a₁ Port.width (by decide), hs₁]
    simp [a₀, thresholdReset, CallWorkspace.reset_stack,
      show Port.width ∈ thresholdWork from by decide]
  have h₂zero : a₂.stacks 0 = [] := h₂empty 0 (by decide)
  let a₃ := afterCopy a₂ Port.available 0 0 1
  have hcopy := GreedyUniformFallbackProgram.copy_eval Port.available 0 a₂
    (by decide) (by decide) (by decide) h₂temporary
  have h₃zero : a₃.stacks 0 = a.stacks Port.available := by
    simp [a₃, afterCopy, StackRoutines.copyStacks, h₂zero, h₂available]
  have h₃width : a₃.stacks Port.width = [] := by
    simpa [a₃, afterCopy, StackRoutines.copyStacks] using h₂width
  obtain ⟨a₄, hwidth, hs₄, hr₄⟩ := widthCall_eval a₃
  let b := workReset a₄
  have hreset₄ := CallWorkspace.reset_eval 0 1 GreedyUniformFallbackProgram.workStacks
    GreedyUniformFallbackProgram.workRegisters a₄
  have h₄empty : WorkEmpty a₄ := by
    intro j hj
    have hjw : j ≠ Port.width := by
      intro h; subst j
      exact (show Port.width ∉ GreedyUniformFallbackProgram.workStacks from by decide) hj
    rw [hs₄]
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp only [Function.update_of_ne hjw, Function.update_of_ne hj0]
      simpa [a₃, afterCopy, StackRoutines.copyStacks, hj0] using h₂empty j hj
  have htime₀ := CallWorkspace.reset_time_le 0 1 thresholdWork
    GreedyUniformFallbackProgram.workRegisters a
  have htime₂ := clean_reset_time_le a₁ h₁empty
  have htime₄ := clean_reset_time_le a₄ h₄empty
  have htotal := hreset₀.seq (hthreshold.seq (hreset₂.seq (hcopy.seq (hwidth.seq hreset₄))))
  refine ⟨_, ?_, b, htotal, ?_⟩
  · rw [h₀ell, h₀degree] at ht
    rw [h₂available, h₃zero]
    have hc : 3 * thresholdWork.length +
        GreedyUniformFallbackProgram.workRegisters.length = 67 := by decide
    unfold preparationBudget
    omega
  · constructor
    · rw [workReset_frame a₄ Port.threshold (by decide), hs₄]
      simp only [Function.update_of_ne (show Port.threshold ≠ Port.width from by decide),
        Function.update_of_ne (show Port.threshold ≠ (0 : Fin 64) from by decide)]
      change (afterCopy a₂ Port.available 0 0 1).stacks Port.threshold = _
      simp only [afterCopy, StackRoutines.copyStacks,
        Function.update_of_ne (show Port.threshold ≠ (0 : Fin 64) from by decide)]
      rw [workReset_frame a₁ Port.threshold (by decide), hs₁]
      simp [h₀ell, h₀degree]
    · rw [workReset_frame a₄ Port.width (by decide), hs₄]
      simp [h₃zero, h₃width]
    · exact workReset_empty a₄
    · rw [workReset_frame a₄ Port.temporary (by decide), hs₄]
      simpa [a₃, afterCopy, StackRoutines.copyStacks] using h₂temporary
    · intro j hj
      have hjwork : j ∉ GreedyUniformFallbackProgram.workStacks := by
        intro h; exact hj (List.mem_append_left _ h)
      have hjt : j ≠ Port.threshold := by
        intro h; subst j; exact hj (by decide)
      have hjw : j ≠ Port.width := by
        intro h; subst j; exact hj (by decide)
      have hj0 : j ≠ 0 := by
        intro h; subst j; exact hj (by decide)
      rw [workReset_frame a₄ j hjwork, hs₄]
      simp only [Function.update_of_ne hjw, Function.update_of_ne hj0]
      change (afterCopy a₂ Port.available 0 0 1).stacks j = _
      simp only [afterCopy, StackRoutines.copyStacks, Function.update_of_ne hj0]
      rw [workReset_frame a₁ j hjwork, hs₁]
      simp [hjt, a₀, thresholdReset, CallWorkspace.reset_stack, hj]
    · intro j hj
      exact CallWorkspace.reset_register 0 1 GreedyUniformFallbackProgram.workStacks
        GreedyUniformFallbackProgram.workRegisters a₄ j hj
    · intro j hj
      have hj0 : j ≠ 0 := by intro h; subst j; simp at hj
      have hj1 : j ≠ 1 := by intro h; subst j; simp at hj
      have h₃reg : a₃.regs j = a₂.regs j :=
        StackRoutines.readRegs_frame a₂.regs 0 1 j none hj0 hj1
      exact (reset_control GreedyUniformFallbackProgram.workStacks a₄ j hj).trans
        ((hr₄ j (by omega)).trans (h₃reg.trans
          ((reset_control GreedyUniformFallbackProgram.workStacks a₁ j hj).trans
            ((hr₁ j (by omega)).trans (reset_control thresholdWork a j hj)))))

theorem prepared_master (a b : Data) (h : Prepared a b) :
    b.stacks Port.ellBinary = a.stacks Port.ellBinary ∧
    b.stacks Port.degreeBinary = a.stacks Port.degreeBinary ∧
    b.stacks Port.available = a.stacks Port.available :=
  ⟨h.frame Port.ellBinary (by decide), h.frame Port.degreeBinary (by decide),
    h.frame Port.available (by decide)⟩

/-- The value-sized unary threshold is uniformly polynomial, including the
small sizes handled by the fallback branch. -/
theorem schedule_product_le (n : ℕ) :
    ComputableContainerSchedule.fingerprintLimit n *
      ComputableContainerSchedule.degree n ≤ (n + 1) ^ 5 := by
  have hell : ComputableContainerSchedule.fingerprintLimit n ≤ n + 1 := by
    unfold ComputableContainerSchedule.fingerprintLimit
    exact Nat.add_le_add_right (Nat.div_le_self n _) 1
  have hdegree : ComputableContainerSchedule.degree n ≤ (n + 1) ^ 4 := by
    unfold ComputableContainerSchedule.degree ContainerEntropy.degree
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_self n _) 1) 4
  calc
    _ ≤ (n + 1) * (n + 1) ^ 4 := Nat.mul_le_mul hell hdegree
    _ = (n + 1) ^ 5 := by ring

/-- An explicit uniform envelope for every restricted available-set query.
Only the ambient width and schedule-word lengths enter the bound. -/
theorem preparationBudget_schedule_le (a : Data) (n L width dirty : ℕ)
    (hell : BinaryArithmetic.toNat (a.stacks Port.ellBinary) =
      ComputableContainerSchedule.fingerprintLimit n)
    (hdegree : BinaryArithmetic.toNat (a.stacks Port.degreeBinary) =
      ComputableContainerSchedule.degree n)
    (hlenEll : (a.stacks Port.ellBinary).length ≤ L)
    (hlenDegree : (a.stacks Port.degreeBinary).length ≤ L)
    (hwidth : (a.stacks Port.available).length ≤ width)
    (hdirty : (thresholdWork.map (fun j => (a.stacks j).length)).sum ≤ dirty) :
    preparationBudget a ≤ 2 * dirty + 100 * (2 * L + 1) ^ 2 +
      36 * ((n + 1) ^ 5 + 1) * (2 * L + 2) + 11 * width + 200 := by
  have hlen : (a.stacks Port.ellBinary).length + (a.stacks Port.degreeBinary).length ≤
      2 * L := by omega
  have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 2
  have hproduct : BinaryArithmetic.toNat (a.stacks Port.ellBinary) *
      BinaryArithmetic.toNat (a.stacks Port.degreeBinary) ≤ (n + 1) ^ 5 := by
    rw [hell, hdegree]
    exact schedule_product_le n
  have hmul := Nat.mul_le_mul
    (Nat.mul_le_mul_left 36 (Nat.add_le_add_right hproduct 1))
    (Nat.add_le_add_right hlen 2)
  unfold preparationBudget GreedyThresholdProgram.budget
  omega

def preparationProgram := compiled prepareThresholdWidth Port.available Port.threshold

theorem prepareThresholdWidth_primitive (a : Data) :
    ∃ b : Data, Prepared a b ∧
      Computation.RunsIn (primitive preparationProgram).step
        (primitiveOverhead preparationProgram * (preparationBudget a + 1))
        (primitiveCfg preparationProgram (a.withPC (some preparationProgram.entry)))
        (primitiveCfg preparationProgram (b.withPC none)) := by
  obtain ⟨time, htime, b, he, hb⟩ := prepareThresholdWidth_eval a
  exact ⟨b, hb, primitive_execution preparationProgram
    ⟨time + 1, Nat.add_le_add_right htime 1,
      compiled_halt_trace he Port.available Port.threshold⟩⟩

/-- This reset is paid even when the guard chooses the small-size fallback.
It establishes the guard operands and both record streams from arbitrary
frontend residue, while preserving all schedule and availability masters. -/
def guardWork : List (Fin 64) :=
  GreedyUniformFallbackProgram.workStacks ++
    [GreedyUniformFallbackProgram.Port.output, GreedyUniformFallbackProgram.Port.source]

abbrev guardReset : Code := CallWorkspace.reset 0 1 guardWork
  GreedyUniformFallbackProgram.workRegisters

def guardResetState (a : Data) : Data := CallWorkspace.resetState 0 1 guardWork
  GreedyUniformFallbackProgram.workRegisters a

theorem guardReset_eval (a : Data) :
    Eval guardReset
      (CallWorkspace.clearTime 0 1 guardWork a +
        GreedyUniformFallbackProgram.workRegisters.length) a (guardResetState a) :=
  CallWorkspace.reset_eval 0 1 guardWork GreedyUniformFallbackProgram.workRegisters a

theorem guardReset_time_le (a : Data) :
    CallWorkspace.clearTime 0 1 guardWork a +
      GreedyUniformFallbackProgram.workRegisters.length ≤
        2 * (guardWork.map (fun j => (a.stacks j).length)).sum + 64 := by
  have h := CallWorkspace.reset_time_le 0 1 guardWork
    GreedyUniformFallbackProgram.workRegisters a
  have hc : 3 * guardWork.length + GreedyUniformFallbackProgram.workRegisters.length = 64 := by
    decide
  omega

theorem guardReset_empty (a : Data) :
    (guardResetState a).stacks 0 = [] ∧
    (guardResetState a).stacks 1 = [] ∧
    (guardResetState a).stacks GreedyUniformFallbackProgram.Port.output = [] ∧
    (guardResetState a).stacks GreedyUniformFallbackProgram.Port.source = [] := by
  simp [guardResetState, CallWorkspace.reset_stack,
    show (0 : Fin 64) ∈ guardWork from by decide,
    show (1 : Fin 64) ∈ guardWork from by decide,
    show GreedyUniformFallbackProgram.Port.output ∈ guardWork from by decide,
    show GreedyUniformFallbackProgram.Port.source ∈ guardWork from by decide]

theorem guardReset_frame (a : Data) (j : Fin 64) (hj : j ∉ guardWork) :
    (guardResetState a).stacks j = a.stacks j := by
  simp [guardResetState, CallWorkspace.reset_stack, hj]

/-- Parameter computation precedes the paid guard. Product/unary-width
construction, target enumeration, canonical-family DP, and greedy execution
all lie inside its true branch. -/
def command (enumerateBuildAndGreedy : Code) : Code := .seq parameters
  (.seq guardReset
    (GreedyUniformFallbackProgram.command (.seq prepareThresholdWidth enumerateBuildAndGreedy)))

def program (enumerateBuildAndGreedy : Code) := compiled (command enumerateBuildAndGreedy)
  Port.frontendSize GreedyUniformFallbackProgram.Port.output

theorem stack_length_le (a : Data) (j : Fin 64) :
    (a.stacks j).length ≤ stackBits a.stacks := by
  unfold stackBits
  exact Finset.single_le_sum (f := fun i : Fin 64 => (a.stacks i).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem eval_live_le {c : Code} {time : ℕ} {a b : Data} (h : Eval c time a b) :
    stackBits b.stacks ≤ stackBits a.stacks + time + 1 := by
  have ht := trace_dataBits (compiled c 0 0) (compiled_halt_trace h 0 0)
  simpa only [dataBits, StructuredProgram.State.withPC, Nat.add_assoc] using ht

theorem list_bits_le (a : Data) (ports : List (Fin 64)) (B : ℕ)
    (hB : stackBits a.stacks ≤ B) :
    (ports.map (fun j => (a.stacks j).length)).sum ≤ ports.length * B := by
  induction ports with
  | nil => simp
  | cons j ports ih =>
    have hj := (stack_length_le a j).trans hB
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- This uniform envelope uses the already measured parameter preparation
and actual frontend live bits. It has no dependence on the selected
available subset except through its ambient-width input representation. -/
def fallbackBudget (a : Data) : ℕ :=
  parametersBudget a + 70 * (stackBits a.stacks + parametersBudget a + 1) +
    12 * (a.stacks Port.frontendAvailable).length + 99

/-- Complete fallback execution from the frontend's original output ports.
The parameter schedule, moves, resets, comparison, and singleton serializer
all execute. The expensive branch needs no execution hypothesis. -/
theorem fallback_trace (expensive : Code) (a : Data)
    (hsmall : BinaryArithmetic.toNat (a.stacks Port.frontendSize) <
      4 * ComputableContainerSchedule.fingerprintLimit
        (BinaryArithmetic.toNat (a.stacks Port.frontendSize))) :
    ∃ time ≤ fallbackBudget a, ∃ b : Data,
      Trace (program expensive) time
        (a.withPC (some (program expensive).entry)) (b.withPC none) ∧
      b.stacks GreedyUniformFallbackProgram.Port.output =
        Encoding.encodeList id [(a.stacks Port.frontendAvailable).reverse] := by
  obtain ⟨p, hp, a₁, hparameters, hm⟩ := parameters_masters_eval a
  let a₂ := guardResetState a₁
  have hreset := guardReset_eval a₁
  obtain ⟨h₂zero, h₂one, h₂out, h₂source⟩ := guardReset_empty a₁
  have h₂tmp : a₂.stacks Port.temporary = [] :=
    (guardReset_frame a₁ Port.temporary (by decide)).trans hm.temporary
  have h₂available : a₂.stacks Port.available = a.stacks Port.frontendAvailable :=
    (guardReset_frame a₁ Port.available (by decide)).trans hm.available
  have h₂size : BinaryArithmetic.toNat (a₂.stacks Port.sizeBinary) =
      BinaryArithmetic.toNat (a.stacks Port.frontendSize) := by
    rw [guardReset_frame a₁ Port.sizeBinary (by decide)]
    exact hm.size
  have h₂four : BinaryArithmetic.toNat (a₂.stacks Port.fourEllBinary) =
      4 * ComputableContainerSchedule.fingerprintLimit
        (BinaryArithmetic.toNat (a.stacks Port.frontendSize)) := by
    rw [guardReset_frame a₁ Port.fourEllBinary (by decide)]
    exact hm.fourEll
  obtain ⟨t, ht, a₃, htest, hguard, h₃zero, _, hframe⟩ :=
    GreedyUniformFallbackProgram.test_eval a₂ h₂zero h₂one h₂tmp
  have hfalse : a₃.regs 0 = false := by
    rw [hguard]
    change decide (BinaryArithmetic.toNat (a₂.stacks Port.fourEllBinary) ≤
      BinaryArithmetic.toNat (a₂.stacks Port.sizeBinary)) = false
    rw [h₂size, h₂four]
    simp [Nat.not_le.mpr hsmall]
  have h₃out : a₃.stacks GreedyUniformFallbackProgram.Port.output = [] :=
    (hframe _ (by decide) (by decide)).trans h₂out
  have h₃tmp : a₃.stacks Port.temporary = [] :=
    (hframe _ (by decide) (by decide)).trans h₂tmp
  have h₃available : a₃.stacks Port.available = a.stacks Port.frontendAvailable :=
    (hframe _ (by decide) (by decide)).trans h₂available
  obtain ⟨b, hfallback, hout, _⟩ :=
    GreedyUniformFallbackProgram.fallbackCall_eval a₃ h₃zero h₃out h₃tmp
  have hbranch := Eval.ite_false
    (yes := .seq GreedyUniformFallbackProgram.reset (.seq prepareThresholdWidth expensive))
    hfalse hfallback
  have htrace := compiled_halt_trace
    (hparameters.seq (hreset.seq (htest.seq hbranch)))
    Port.frontendSize GreedyUniformFallbackProgram.Port.output
  let B := stackBits a.stacks + parametersBudget a + 1
  have hbits₁ : stackBits a₁.stacks ≤ B := by
    have h := eval_live_le hparameters
    dsimp [B]
    omega
  have hguardbits := list_bits_le a₁ guardWork B hbits₁
  have hresetTime := guardReset_time_le a₁
  have hguardLength : guardWork.length = 18 := by decide
  rw [hguardLength] at hguardbits
  have hnlen : (a₂.stacks Port.sizeBinary).length ≤ B := by
    rw [guardReset_frame a₁ Port.sizeBinary (by decide)]
    exact (stack_length_le a₁ Port.sizeBinary).trans hbits₁
  have hflen : (a₂.stacks Port.fourEllBinary).length ≤ B := by
    rw [guardReset_frame a₁ Port.fourEllBinary (by decide)]
    exact (stack_length_le a₁ Port.fourEllBinary).trans hbits₁
  refine ⟨_, ?_, b, htrace, ?_⟩
  · change t ≤ 17 * ((a₂.stacks Port.sizeBinary).length +
      (a₂.stacks Port.fourEllBinary).length) + 18 at ht
    rw [h₃available]
    change _ ≤ parametersBudget a + 70 * B +
      12 * (a.stacks Port.frontendAvailable).length + 99
    omega
  · simpa only [h₃available] using hout

theorem fallback_primitive (expensive : Code) (a : Data)
    (hsmall : BinaryArithmetic.toNat (a.stacks Port.frontendSize) <
      4 * ComputableContainerSchedule.fingerprintLimit
        (BinaryArithmetic.toNat (a.stacks Port.frontendSize))) :
    ∃ b : Data,
      Computation.RunsIn (primitive (program expensive)).step
        (primitiveOverhead (program expensive) * fallbackBudget a)
        (primitiveCfg (program expensive) (a.withPC (some (program expensive).entry)))
        (primitiveCfg (program expensive) (b.withPC none)) ∧
      b.stacks GreedyUniformFallbackProgram.Port.output =
        Encoding.encodeList id [(a.stacks Port.frontendAvailable).reverse] := by
  obtain ⟨time, ht, b, htrace, hout⟩ := fallback_trace expensive a hsmall
  exact ⟨b, primitive_execution _ ⟨time, ht, htrace⟩, hout⟩

end Sudoku.GreedyPreparationProgram
