import Sudoku.GreedySmallSizeGuardProgram
import Sudoku.GreedyFallbackProgram
import Sudoku.CallWorkspace
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# The uniform preprocessing guard and available-set fallback

The guard executes before the entire expensive frontend. Its false branch
requires no execution premise for that frontend: actual bit instructions emit
exactly the singleton available-mask record, uniformly for recovery queries.
-/

namespace Sudoku.GreedyUniformFallbackProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 20 64
abbrev Code := Cmd 20 64

namespace Port
abbrev n : Fin 64 := 44
abbrev fourEll : Fin 64 := 45
abbrev output : Fin 64 := 47
abbrev ground : Fin 64 := 51
abbrev source : Fin 64 := 61
abbrev temporary : Fin 64 := 62
end Port

def registers {n : ℕ} (hn : n ≤ 20) (i : Fin n) : Fin 20 := i.castLE hn

theorem registers_injective {n : ℕ} (hn : n ≤ 20) : Function.Injective (registers hn) := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 20 => i.val) h)

def guardStacks : Fin 2 → Fin 64 := ![0, 1]
def fallbackStacks : Fin 6 → Fin 64 := ![Port.ground, 0, Port.output, Port.source, Port.temporary, 2]

theorem guardStacks_injective : Function.Injective guardStacks := by decide
theorem fallbackStacks_injective : Function.Injective fallbackStacks := by decide

abbrev copy (source destination : Fin 64) : Code :=
  .call (StackRoutines.copyProgram source destination Port.temporary 0 1)

abbrev guardCall : Code := .call (ProgramLinking.liftProgram
  GreedySmallSizeGuardProgram.program (registers (by decide)) guardStacks)

abbrev fallbackCall : Code := .call (ProgramLinking.liftProgram
  GreedyFallbackProgram.program (registers (by decide)) fallbackStacks)

abbrev test : Code := .seq (copy Port.n 0) (.seq (copy Port.fourEll 1) guardCall)

def workStacks : List (Fin 64) := (List.finRange 16).map (fun i => i.castLE (by decide))
def workRegisters : List (Fin 20) := (List.finRange 10).map (registers (by decide))
abbrev reset : Code := CallWorkspace.reset 0 1 workStacks workRegisters

/-- `expensive` includes target enumeration, canonical-family dynamic
programming, and all fingerprint runs. It is fixed code, not runtime data. -/
def command (expensive : Code) : Code := .seq test (.ite 0 (.seq reset expensive) fallbackCall)
def program (expensive : Code) := compiled (command expensive) Port.ground Port.output

theorem copy_eval (source destination : Fin 64) (a : Data)
    (hsd : source ≠ destination) (hst : source ≠ Port.temporary)
    (htd : Port.temporary ≠ destination) (ht : a.stacks Port.temporary = []) :
    Eval (copy source destination) (7 * (a.stacks source).length + 5) a
      (afterCopy a source destination 0 1) :=
  SubexpScanPrimitives.copy_eval a source destination Port.temporary 0 1 hsd hst htd
    (by decide) ht

theorem guardCall_eval (a : Data) :
    ∃ b : Data, Eval guardCall (10 * max (a.stacks 0).length (a.stacks 1).length + 8) a b ∧
      b.regs 0 = decide (BinaryArithmetic.toNat (a.stacks 1) ≤ BinaryArithmetic.toNat (a.stacks 0)) ∧
      b.stacks 0 = [] ∧ b.stacks 1 = [] ∧
      (∀ j : Fin 64, j ≠ 0 → j ≠ 1 → b.stacks j = a.stacks j) := by
  let reg : Fin 8 → Fin 20 := registers (by decide)
  let smallRegs : Fin 8 → Bool := fun i => a.regs (reg i)
  obtain ⟨rf, ht, hout⟩ := GreedySmallSizeGuardProgram.guard_trace smallRegs (a.stacks 0) (a.stacks 1)
  let b := embedState reg guardStacks a (GreedySmallSizeGuardProgram.data rf [] [])
  have he := eval_call_lifted GreedySmallSizeGuardProgram.program reg guardStacks a
    (registers_injective (by decide)) guardStacks_injective ht
  have hstart : embedState reg guardStacks a
      (GreedySmallSizeGuardProgram.data smallRegs (a.stacks 0) (a.stacks 1)) = a := by
    apply embedState_eq reg guardStacks (registers_injective (by decide)) guardStacks_injective
      a a (GreedySmallSizeGuardProgram.data smallRegs (a.stacks 0) (a.stacks 1))
    · intro i; rfl
    · intro i; fin_cases i <;> rfl
    · intros; rfl
    · intros; rfl
  rw [hstart] at he
  refine ⟨b, he, ?_, ?_, ?_, ?_⟩
  · exact (embedState_register reg guardStacks a _ (registers_injective (by decide)) 0).trans hout
  · exact embedState_stack reg guardStacks a _ guardStacks_injective 0
  · exact embedState_stack reg guardStacks a _ guardStacks_injective 1
  · intro j hj0 hj1
    apply embedState_stack_frame reg guardStacks a _ j
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hj0 hi.symm
    · exact hj1 hi.symm

theorem fallbackCall_eval (a : Data) (h0 : a.stacks 0 = [])
    (hout : a.stacks Port.output = []) (htmp : a.stacks Port.temporary = []) :
    ∃ b : Data, Eval fallbackCall (12 * (a.stacks Port.ground).length + 15) a b ∧
      b.stacks Port.output = Encoding.encodeList id [(a.stacks Port.ground).reverse] ∧
      b.stacks Port.ground = a.stacks Port.ground := by
  let reg : Fin 3 → Fin 20 := registers (by decide)
  let smallRegs : Fin 3 → Bool := fun i => a.regs (reg i)
  obtain ⟨rf, ht⟩ := GreedyFallbackProgram.fallback_trace smallRegs
    (a.stacks Port.ground) (a.stacks Port.source) (a.stacks 2)
  let small := GreedyFallbackProgram.data smallRegs (a.stacks Port.ground) [] []
    (a.stacks Port.source) [] (a.stacks 2)
  let result := GreedyFallbackProgram.data rf (a.stacks Port.ground) []
    (Encoding.encodeList id [(a.stacks Port.ground).reverse]) (a.stacks Port.source) [] (a.stacks 2)
  let b := embedState reg fallbackStacks a result
  have he := eval_call_lifted GreedyFallbackProgram.program reg fallbackStacks a
    (registers_injective (by decide)) fallbackStacks_injective ht
  have hstart : embedState reg fallbackStacks a small = a := by
    apply embedState_eq reg fallbackStacks (registers_injective (by decide)) fallbackStacks_injective
      a a small
    · intro i; rfl
    · intro i
      fin_cases i
      · rfl
      · exact h0
      · exact hout
      · rfl
      · exact htmp
      · rfl
    · intros; rfl
    · intros; rfl
  rw [hstart] at he
  exact ⟨b, he, embedState_stack reg fallbackStacks a result fallbackStacks_injective 2,
    embedState_stack reg fallbackStacks a result fallbackStacks_injective 0⟩

/-- Every copied input bit and every comparator instruction is paid. All
ports outside the two scratch operands, including the available mask and
output stream, are preserved. -/
theorem test_eval (a : Data) (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = [])
    (htmp : a.stacks Port.temporary = []) :
    ∃ time ≤ 17 * ((a.stacks Port.n).length + (a.stacks Port.fourEll).length) + 18, ∃ b : Data,
      Eval test time a b ∧
      b.regs 0 = decide (BinaryArithmetic.toNat (a.stacks Port.fourEll) ≤
        BinaryArithmetic.toNat (a.stacks Port.n)) ∧
      b.stacks 0 = [] ∧ b.stacks 1 = [] ∧
      (∀ j : Fin 64, j ≠ 0 → j ≠ 1 → b.stacks j = a.stacks j) := by
  let a₁ := afterCopy a Port.n 0 0 1
  let a₂ := afterCopy a₁ Port.fourEll 1 0 1
  have htmp₁ : a₁.stacks Port.temporary = [] := by
    simpa [a₁, afterCopy, StackRoutines.copyStacks, Port.temporary] using htmp
  have hn : a₂.stacks 0 = a.stacks Port.n := by
    simp [a₂, a₁, afterCopy, StackRoutines.copyStacks, h0]
  have hell : a₂.stacks 1 = a.stacks Port.fourEll := by
    simp [a₂, a₁, afterCopy, StackRoutines.copyStacks, h1, Port.fourEll]
  have hell₁ : a₁.stacks Port.fourEll = a.stacks Port.fourEll := by
    simp [a₁, afterCopy, StackRoutines.copyStacks, Port.fourEll]
  have hc₁ := copy_eval Port.n 0 a (by decide) (by decide) (by decide) htmp
  have hc₂ := copy_eval Port.fourEll 1 a₁ (by decide) (by decide) (by decide) htmp₁
  obtain ⟨b, hg, hb, hb0, hb1, hframe⟩ := guardCall_eval a₂
  refine ⟨_, ?_, b, hc₁.seq (hc₂.seq hg), ?_, hb0, hb1, ?_⟩
  · simp only [hn, hell, hell₁]
    have hm : max (a.stacks Port.n).length (a.stacks Port.fourEll).length ≤
        (a.stacks Port.n).length + (a.stacks Port.fourEll).length :=
      max_le (by omega) (by omega)
    omega
  · simpa only [hn, hell] using hb
  · intro j hj0 hj1
    rw [hframe j hj0 hj1]
    simp [a₂, a₁, afterCopy, StackRoutines.copyStacks, hj0, hj1]

/-- This complete fallback execution has no premise about the expensive
frontend. Its instruction table is present, but its branch is not visited.
The output is the caller's actual available mask, even on a restricted query. -/
theorem uniform_fallback_trace (expensive : Code) (a : Data)
    (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = [])
    (hout : a.stacks Port.output = []) (htmp : a.stacks Port.temporary = [])
    (hsmall : BinaryArithmetic.toNat (a.stacks Port.n) <
      BinaryArithmetic.toNat (a.stacks Port.fourEll)) :
    ∃ time ≤ 17 * ((a.stacks Port.n).length + (a.stacks Port.fourEll).length) +
        12 * (a.stacks Port.ground).length + 35, ∃ b : Data,
      Trace (program expensive) time (a.withPC (some (program expensive).entry)) (b.withPC none) ∧
      b.stacks Port.output = Encoding.encodeList id [(a.stacks Port.ground).reverse] := by
  obtain ⟨t, ht, middle, he, hg, hm0, _, hframe⟩ := test_eval a h0 h1 htmp
  have hmout : middle.stacks Port.output = [] := by
    rw [hframe Port.output (by decide) (by decide)]
    exact hout
  have hmtmp : middle.stacks Port.temporary = [] := by
    rw [hframe Port.temporary (by decide) (by decide)]
    exact htmp
  have hmground : middle.stacks Port.ground = a.stacks Port.ground :=
    hframe Port.ground (by decide) (by decide)
  have hfalse : middle.regs 0 = false := by
    rw [hg]
    simp [Nat.not_le.mpr hsmall]
  obtain ⟨b, hf, hb, _⟩ := fallbackCall_eval middle hm0 hmout hmtmp
  have htotal := compiled_halt_trace
    (he.seq (Eval.ite_false (yes := .seq reset expensive) hfalse hf)) Port.ground Port.output
  refine ⟨_, ?_, b, htotal, ?_⟩
  · rw [hmground]
    omega
  · simpa only [hmground] using hb

theorem uniform_fallback_primitive (expensive : Code) (a : Data)
    (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = [])
    (hout : a.stacks Port.output = []) (htmp : a.stacks Port.temporary = [])
    (hsmall : BinaryArithmetic.toNat (a.stacks Port.n) <
      BinaryArithmetic.toNat (a.stacks Port.fourEll)) :
    ∃ b : Data,
      Computation.RunsIn (primitive (program expensive)).step
        (primitiveOverhead (program expensive) *
          (17 * ((a.stacks Port.n).length + (a.stacks Port.fourEll).length) +
            12 * (a.stacks Port.ground).length + 35))
        (primitiveCfg (program expensive) (a.withPC (some (program expensive).entry)))
        (primitiveCfg (program expensive) (b.withPC none)) ∧
      b.stacks Port.output = Encoding.encodeList id [(a.stacks Port.ground).reverse] := by
  obtain ⟨time, htime, b, ht, hb⟩ := uniform_fallback_trace expensive a h0 h1 hout htmp hsmall
  exact ⟨b, primitive_execution _ ⟨time, htime, ht⟩, hb⟩

/-- Schedule- and set-level specialization for recovery queries. The runtime
bound depends on the ambient mask width, not on which subset remains available. -/
theorem restricted_schedule_fallback {width : ℕ} (available : Finset (Fin width))
    (n ell : ℕ) (expensive : Code) (a : Data)
    (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = [])
    (hout : a.stacks Port.output = []) (htmp : a.stacks Port.temporary = [])
    (hn : BinaryArithmetic.toNat (a.stacks Port.n) = n)
    (hell : BinaryArithmetic.toNat (a.stacks Port.fourEll) = 4 * ell)
    (havailable : a.stacks Port.ground = List.ofFn (fun i : Fin width => decide (i ∈ available)))
    (hsmall : n < 4 * ell) :
    ∃ time ≤ 17 * ((a.stacks Port.n).length + (a.stacks Port.fourEll).length) +
        12 * width + 35, ∃ b : Data,
      Trace (program expensive) time (a.withPC (some (program expensive).entry)) (b.withPC none) ∧
      b.stacks Port.output = Encoding.encodeList id
        [(List.ofFn (fun i : Fin width => decide (i ∈ available))).reverse] := by
  have hsmall' : BinaryArithmetic.toNat (a.stacks Port.n) <
      BinaryArithmetic.toNat (a.stacks Port.fourEll) := by
    rw [hn, hell]
    exact hsmall
  simpa only [havailable, List.length_ofFn] using
    uniform_fallback_trace expensive a h0 h1 hout htmp hsmall'

end Sudoku.GreedyUniformFallbackProgram
