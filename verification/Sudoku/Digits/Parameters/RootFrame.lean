import OAI.Algorithms.SubexponentialSAT.ArithmeticExpressionSupport
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram

/-! Setup and teardown of the counted integer-root search. The input is
retained during the search so each successive power can be compared with it. -/

namespace Sudoku.Frontier.DigitParamRootFrame

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ArithmeticExpressionSupport

abbrev Data := State 8 16

def frame (q counter root one exponent : List Bool) (i : Fin 16) : List Bool :=
  if i = 0 then q else if i = 1 then counter else if i = 3 then root else
  if i = 6 then one else if i = 7 then exponent else []

abbrev initCmd (e : ℕ) : Cmd 8 16 :=
  .seq (copyCmd 0 1 15) (.seq (pushWord 6 [true]) (pushWord 7 e.bits))

theorem initialize_eval (e : ℕ) (xs : List Bool) :
    ∃ rf : Fin 8 → Bool, Eval (initCmd e) (7 * xs.length + 7 + 2 * e.bits.length)
      (StructuredProgram.ioState (0 : Fin 16) xs)
      ⟨rf, frame xs xs [] [true] e.bits⟩ := by
  let a : Data := StructuredProgram.ioState 0 xs
  let b : Data := ⟨readRegs a.regs 0 1 none, Function.update a.stacks 1 xs⟩
  have hcopy : Eval (copyCmd 0 1 15) (7 * xs.length + 5) a b := by
    exact copy_eval 0 1 15 a (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨rf, hset⟩ := pushWord_eval 6 [true] b
  let c : Data := ⟨rf, Function.update b.stacks 6 [true]⟩
  change Eval _ 2 b c at hset
  obtain ⟨rf', hexp⟩ := pushWord_eval 7 e.bits c
  have hc7 : c.stacks 7 = [] := by rfl
  rw [hc7, List.append_nil] at hexp
  have hframe : Function.update c.stacks 7 e.bits = frame xs xs [] [true] e.bits := by
    funext i
    fin_cases i <;> rfl
  rw [hframe] at hexp
  refine ⟨rf', ?_⟩
  rw [show 7 * xs.length + 7 + 2 * e.bits.length =
    (7 * xs.length + 5) + (2 + 2 * e.bits.length) by omega]
  exact hcopy.seq (hset.seq hexp)

abbrev finish : Cmd 8 16 :=
  .seq (clearCmd 0) (.seq (clearCmd 1) (.seq (clearCmd 6)
    (.seq (clearCmd 7) RegisterResetProgram.all)))

theorem finish_eval (rf : Fin 8 → Bool) (xs counter root : List Bool) (e : ℕ) :
    Eval finish (2 * (xs.length + counter.length + e.bits.length) + 22)
      ⟨rf, frame xs counter root [true] e.bits⟩
      (StructuredProgram.ioState 3 root) := by
  let a : Data := ⟨rf, frame xs counter root [true] e.bits⟩
  let zap (p : Fin 16) (z : Data) : Data :=
    ⟨readRegs z.regs 0 1 none, Function.update z.stacks p []⟩
  let b := zap 0 a
  let c := zap 1 b
  let d := zap 6 c
  let f := zap 7 d
  have h0 : Eval (clearCmd 0) (2 * xs.length + 3) a b := clear_eval 0 a
  have h1 : Eval (clearCmd 1) (2 * counter.length + 3) b c := clear_eval 1 b
  have h6 : Eval (clearCmd 6) 5 c d := clear_eval 6 c
  have h7 : Eval (clearCmd 7) (2 * e.bits.length + 3) d f := clear_eval 7 d
  have hfinal : RegisterResetProgram.zeroed f = StructuredProgram.ioState 3 root := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> rfl
  have hreg := RegisterResetProgram.all_eval f
  rw [hfinal] at hreg
  have hall := h0.seq (h1.seq (h6.seq (h7.seq hreg)))
  rw [show 2 * (xs.length + counter.length + e.bits.length) + 22 =
    (2 * xs.length + 3) + ((2 * counter.length + 3) + (5 + ((2 * e.bits.length + 3) + 8))) by omega]
  exact hall

end Sudoku.Frontier.DigitParamRootFrame
