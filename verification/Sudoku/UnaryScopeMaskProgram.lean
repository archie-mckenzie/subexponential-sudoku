import Sudoku.FourScopeMaskCall
import Sudoku.UnaryPulseProgram
import OAI.Algorithms.SubexponentialSAT.StructuredCalls
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
A fixed ten-stack program converts four unary arithmetic offsets into the
forward requirement mask. Pulse preparation, the four-way mask scan, and its
output reversal all have measured source instruction traces. This is the
prepared unary-offset boundary; the outer parser constructs the offsets.
-/

namespace Sudoku.UnaryScopeMaskProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 6 10
abbrev Regs := Fin 6 → Bool

/-- Width, four unary operands, four pulse words, and one scan accumulator. -/
def data (r : Regs) (width a b c d pa pb pc pd out : List Bool) : Data :=
  ⟨r, ![width, a, b, c, d, pa, pb, pc, pd, out]⟩

def unary (n : ℕ) : List Bool := List.replicate n true

def mask (n a b c d : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = d))

def maskPorts : Fin 6 → Fin 10 := ![0, 5, 6, 7, 8, 9]

theorem maskPorts_injective : Function.Injective maskPorts := by decide

abbrev pulseCommand (src dst : Fin 10) : Cmd 6 10 :=
  .call (UnaryPulseProgram.program src dst (0 : Fin 6) 5)

abbrev maskCommand : Cmd 6 10 :=
  .call (ProgramLinking.liftProgram FourScopeMaskProgram.wordProgram id maskPorts)

abbrev pulseCommands : Cmd 6 10 :=
  .seq (pulseCommand 1 5)
    (.seq (pulseCommand 2 6) (.seq (pulseCommand 3 7) (pulseCommand 4 8)))

/-- All finite code and port maps are fixed independently of the inputs. -/
abbrev command : Cmd 6 10 := .seq pulseCommands maskCommand

private theorem state_ext {a b : Data}
    (hr : a.regs = b.regs) (hs : a.stacks = b.stacks) : a = b := by
  cases a; cases b; cases hr; cases hs; rfl

/-- The relocated scanner is an actual finite subprogram on the four pulse
ports. All four counters are consumed when their positions lie below `n`. -/
theorem mask_eval (r : Regs) (n a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    ∃ t ≤ 13 * n + 6, ∃ rf : Regs,
      Eval maskCommand t
        (data r (unary n) [] [] [] []
          (FourScopeMaskProgram.pulse a) (FourScopeMaskProgram.pulse b)
          (FourScopeMaskProgram.pulse c) (FourScopeMaskProgram.pulse d) [])
        (data rf (mask n a b c d) [] [] [] [] [] [] [] [] []) := by
  let input := data r (unary n) [] [] [] []
    (FourScopeMaskProgram.pulse a) (FourScopeMaskProgram.pulse b)
    (FourScopeMaskProgram.pulse c) (FourScopeMaskProgram.pulse d) []
  obtain ⟨t, ht, out, he, hs⟩ := FourScopeMaskCall.eval id maskPorts
    Function.injective_id maskPorts_injective input (unary n)
    (FourScopeMaskProgram.pulse a) (FourScopeMaskProgram.pulse b)
    (FourScopeMaskProgram.pulse c) (FourScopeMaskProgram.pulse d)
    rfl rfl rfl rfl rfl rfl
    (by simpa [unary, FourScopeMaskProgram.pulse] using ha)
    (by simpa [unary, FourScopeMaskProgram.pulse] using hb)
    (by simpa [unary, FourScopeMaskProgram.pulse] using hc)
    (by simpa [unary, FourScopeMaskProgram.pulse] using hd)
  have hfinal : out = data out.regs (mask n a b c d) [] [] [] [] [] [] [] [] [] := by
    apply state_ext
    · rfl
    · rw [hs]
      funext i
      fin_cases i <;>
        simp [FourScopeMaskCall.resultStacks, input, data, maskPorts, unary,
          FourScopeMaskProgram.merged_pulse, mask]
  rw [hfinal] at he
  exact ⟨t, by simpa [unary] using ht, out.regs, he⟩

/-- Convert all four offsets and scan the resulting pulses. The bound
counts every pulse-preparation instruction and every mask-scanner instruction. -/
theorem command_eval (r : Regs) (n a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    ∃ t ≤ 100 * (n + 1), ∃ rf : Regs,
      Eval command t
        (data r (unary n) (unary a) (unary b) (unary c) (unary d) [] [] [] [] [])
        (data rf (mask n a b c d) [] [] [] [] [] [] [] [] []) := by
  let d0 := data r (unary n) (unary a) (unary b) (unary c) (unary d) [] [] [] [] []
  let d1 := UnaryPulseProgram.after 1 5 (0 : Fin 6) 5 d0
  let d2 := UnaryPulseProgram.after 2 6 (0 : Fin 6) 5 d1
  let d3 := UnaryPulseProgram.after 3 7 (0 : Fin 6) 5 d2
  let d4 := UnaryPulseProgram.after 4 8 (0 : Fin 6) 5 d3
  have hsrc1 : d0.stacks 1 = unary a := rfl
  have hsrc2 : d1.stacks 2 = unary b := by
    simp [d1, d0, UnaryPulseProgram.after, UnaryPulseProgram.pulseStacks, data]
  have hsrc3 : d2.stacks 3 = unary c := by
    simp [d2, d1, d0, UnaryPulseProgram.after, UnaryPulseProgram.pulseStacks, data]
  have hsrc4 : d3.stacks 4 = unary d := by
    simp [d3, d2, d1, d0, UnaryPulseProgram.after, UnaryPulseProgram.pulseStacks, data]
  have h1 : Eval (pulseCommand 1 5) (4 * a + 5) d0 d1 := by
    simpa only [hsrc1, unary, List.length_replicate] using
      UnaryPulseProgram.eval 1 5 (0 : Fin 6) 5 (by decide) (by decide) d0
  have h2 : Eval (pulseCommand 2 6) (4 * b + 5) d1 d2 := by
    simpa only [hsrc2, unary, List.length_replicate] using
      UnaryPulseProgram.eval 2 6 (0 : Fin 6) 5 (by decide) (by decide) d1
  have h3 : Eval (pulseCommand 3 7) (4 * c + 5) d2 d3 := by
    simpa only [hsrc3, unary, List.length_replicate] using
      UnaryPulseProgram.eval 3 7 (0 : Fin 6) 5 (by decide) (by decide) d2
  have h4 : Eval (pulseCommand 4 8) (4 * d + 5) d3 d4 := by
    simpa only [hsrc4, unary, List.length_replicate] using
      UnaryPulseProgram.eval 4 8 (0 : Fin 6) 5 (by decide) (by decide) d3
  have hready : d4 = data d4.regs (unary n) [] [] [] []
      (FourScopeMaskProgram.pulse a) (FourScopeMaskProgram.pulse b)
      (FourScopeMaskProgram.pulse c) (FourScopeMaskProgram.pulse d) [] := by
    apply state_ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [d4, d3, d2, d1, d0, UnaryPulseProgram.after,
          UnaryPulseProgram.pulseStacks, data, unary, FourScopeMaskProgram.pulse]
  have hp : Eval pulseCommands
      ((4 * a + 5) + ((4 * b + 5) + ((4 * c + 5) + (4 * d + 5)))) d0 d4 :=
    h1.seq (h2.seq (h3.seq h4))
  rw [hready] at hp
  obtain ⟨tm, htm, rf, hm⟩ := mask_eval d4.regs n a b c d ha hb hc hd
  refine ⟨((4 * a + 5) + ((4 * b + 5) + ((4 * c + 5) + (4 * d + 5)))) + tm,
    by omega, rf, hp.seq hm⟩

/-- Four seven-label conversions and one fifteen-label scan, plus the final halt. -/
def program : Program 6 10 44 := StructuredCalls.compiled command (0 : Fin 10) 0

/-- Source compilation and primitive compilation add only fixed overheads.
The terminal boundary has the mask in stack zero and every work stack empty. -/
theorem primitive_correct (r : Regs) (n a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    ∃ rf : Regs, Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (100 * (n + 1) + 1))
      (primitiveCfg program
        ((data r (unary n) (unary a) (unary b) (unary c) (unary d)
          [] [] [] [] []).withPC (some program.entry)))
      (primitiveCfg program
        ((data rf (mask n a b c d) [] [] [] [] [] [] [] [] []).withPC none)) := by
  obtain ⟨t, ht, rf, he⟩ := command_eval r n a b c d ha hb hc hd
  have hh := primitive_trace program (compiled_halt_trace he (0 : Fin 10) 0)
  exact ⟨rf, hh.mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1))⟩

end Sudoku.UnaryScopeMaskProgram
