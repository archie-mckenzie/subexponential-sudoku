import Sudoku.GreedyFalseUnaryProgram
import OAI.Algorithms.SubexponentialSAT.ArithmeticCalls
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-!
# Physical construction of the greedy stopping threshold

The fixed program multiplies two preserved binary operands and converts the
actual product word into false-unary form. Its value-sized cost is appropriate
for the polynomial-sized schedule product `ell*d`, not for cover weights.
-/

namespace Sudoku.GreedyThresholdProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 8 8
abbrev Code := Cmd 8 8

def multiplication : ArithmeticCalls.Ports 8 where
  left := 0
  right := 1
  out := 2
  work := ⟨![3, 4, 5, 6, 7], by decide⟩
  out_ne_left := by decide
  out_ne_right := by decide
  work_ne_left := by decide
  work_ne_right := by decide
  work_ne_out := by decide

def unaryRegisters (i : Fin 3) : Fin 8 := i.castLE (by decide)
def unaryStacks : Fin 3 → Fin 8 := ![2, 3, 4]

theorem unaryRegisters_injective : Function.Injective unaryRegisters := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

theorem unaryStacks_injective : Function.Injective unaryStacks := by decide

abbrev unaryCall : Code := .call (ProgramLinking.liftProgram
  GreedyFalseUnaryProgram.program unaryRegisters unaryStacks)

abbrev command : Code := .seq (ArithmeticCalls.multiplyAt multiplication) unaryCall
def program := compiled command 0 2

def data (regs : Fin 8 → Bool) (ell degree product : List Bool) : Data :=
  ⟨regs, ![ell, degree, product, [], [], [], [], []]⟩

def budget (ell degree : List Bool) : ℕ :=
  100 * (ell.length + degree.length + 1) ^ 2 +
    36 * (BinaryArithmetic.toNat ell * BinaryArithmetic.toNat degree + 1) *
      (ell.length + degree.length + 2)

/-- The two source words are preserved, all five arithmetic work words are
empty on return, and the output is the actual required false-unary product. -/
theorem command_eval (regs : Fin 8 → Bool) (ell degree : List Bool) :
    ∃ time ≤ budget ell degree, ∃ e : Data,
      Eval command time (data regs ell degree []) e ∧
      e.stacks 0 = ell ∧ e.stacks 1 = degree ∧
      e.stacks 2 = List.replicate
        (BinaryArithmetic.toNat ell * BinaryArithmetic.toNat degree) false ∧
      (∀ i : Fin 8, 3 ≤ i.val → e.stacks i = []) := by
  have hv : ArithmeticCalls.Valid multiplication (data regs ell degree []) := by
    constructor
    · rfl
    · intro i
      fin_cases i <;> rfl
  obtain ⟨t, rf, word, hm, hvalue, hlength, htime⟩ :=
    ArithmeticCalls.multiplyAt_eval multiplication (data regs ell degree []) hv
  have hmout : (⟨rf, Function.update (data regs ell degree []).stacks multiplication.out word⟩ : Data) =
      data rf ell degree word := by
    apply state_ext
    · rfl
    · funext i
      fin_cases i <;> simp [data, multiplication]
  rw [hmout] at hm
  change BinaryArithmetic.toNat word = BinaryArithmetic.toNat ell * BinaryArithmetic.toNat degree at hvalue
  change word.length ≤ ell.length + degree.length + 1 at hlength
  change t ≤ 100 * (ell.length + degree.length + 1) ^ 2 at htime
  let a := data rf ell degree word
  let small := CounterConversions.state (rf ∘ unaryRegisters) word []
  let result := CounterConversions.state CounterConversions.zeroRegs
    (List.replicate (BinaryArithmetic.toNat word) false) []
  have hproject : projectState unaryRegisters unaryStacks a = small := by
    apply state_ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  obtain ⟨u, hu, ht⟩ := GreedyFalseUnaryProgram.runs_toNat (rf ∘ unaryRegisters) word
  have ht' : Trace GreedyFalseUnaryProgram.program u
      ((projectState unaryRegisters unaryStacks a).withPC
        (some GreedyFalseUnaryProgram.program.entry)) (result.withPC none) := by
    rw [hproject]
    exact ht
  have he := eval_call_from_state GreedyFalseUnaryProgram.program unaryRegisters unaryStacks a
    unaryRegisters_injective unaryStacks_injective ht'
  let e := embedState unaryRegisters unaryStacks a result
  refine ⟨t + u, ?_, e, hm.seq he, ?_, ?_, ?_, ?_⟩
  · have hbound : 36 * (BinaryArithmetic.toNat word + 1) * (word.length + 1) ≤
        36 * (BinaryArithmetic.toNat ell * BinaryArithmetic.toNat degree + 1) *
          (ell.length + degree.length + 2) := by
      rw [hvalue]
      exact Nat.mul_le_mul_left _ (by omega)
    dsimp [budget]
    omega
  · exact embedState_stack_frame unaryRegisters unaryStacks a result 0 (by decide)
  · exact embedState_stack_frame unaryRegisters unaryStacks a result 1 (by decide)
  · have h := embedState_stack unaryRegisters unaryStacks a result unaryStacks_injective 0
    simpa [e, result, CounterConversions.state, unaryStacks, hvalue] using h
  · intro i hi
    fin_cases i
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · exact embedState_stack unaryRegisters unaryStacks a result unaryStacks_injective 1
    · exact embedState_stack unaryRegisters unaryStacks a result unaryStacks_injective 2
    · exact embedState_stack_frame unaryRegisters unaryStacks a result 5 (by decide)
    · exact embedState_stack_frame unaryRegisters unaryStacks a result 6 (by decide)
    · exact embedState_stack_frame unaryRegisters unaryStacks a result 7 (by decide)

theorem threshold_runs (regs : Fin 8 → Bool) (ell degree : List Bool) :
    ∃ e : Data, RunsIn program (budget ell degree + 1)
      ((data regs ell degree []).withPC (some program.entry)) (e.withPC none) ∧
      e.stacks 0 = ell ∧ e.stacks 1 = degree ∧
      e.stacks 2 = List.replicate
        (BinaryArithmetic.toNat ell * BinaryArithmetic.toNat degree) false ∧
      (∀ i : Fin 8, 3 ≤ i.val → e.stacks i = []) := by
  obtain ⟨time, htime, e, he, h0, h1, h2, hw⟩ := command_eval regs ell degree
  exact ⟨e, ⟨time + 1, Nat.add_le_add_right htime 1, compiled_halt_trace he 0 2⟩, h0, h1, h2, hw⟩

theorem threshold_primitive (regs : Fin 8 → Bool) (ell degree : List Bool) :
    ∃ e : Data,
      Computation.RunsIn (primitive program).step (primitiveOverhead program * (budget ell degree + 1))
        (primitiveCfg program ((data regs ell degree []).withPC (some program.entry)))
        (primitiveCfg program (e.withPC none)) ∧
      e.stacks 2 = List.replicate
        (BinaryArithmetic.toNat ell * BinaryArithmetic.toNat degree) false := by
  obtain ⟨e, ht, _, _, h2, _⟩ := threshold_runs regs ell degree
  exact ⟨e, primitive_execution _ ht, h2⟩

end Sudoku.GreedyThresholdProgram
