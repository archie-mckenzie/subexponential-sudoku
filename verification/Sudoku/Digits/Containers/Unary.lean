import Sudoku.Digits.Containers.UnarySpec
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! A fixed binary parameter routine followed by the native unary materializer.
The bound includes both calls and bounds the work on padded binary words. -/
namespace Sudoku.Frontier.RawUnary

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open ParameterPreparationProgram
open BinaryArithmetic (toNat)

variable {l : ℕ}

abbrev command (p : Program 8 22 l) : Cmd 8 25 :=
  .seq (.call (ProgramLinking.liftProgram p id scheduleStacks)) unaryCall

def program (p : Program 8 22 l) := compiled (command p) (0 : Fin 25) 24

def timeBound (T : ℕ → ℕ → ℕ) (n L : ℕ) : ℕ :=
  T n L + 128 * (6 * n + 6) * (L + T n L + 1) + 2

private theorem unary_cost (n e W : ℕ) (d : ParameterScheduleProgram.Data)
    (hn : toNat (d.stacks 0) = n)
    (he : toNat (d.stacks 6) = e)
    (h4 : toNat (d.stacks 12) = 4 * e)
    (hle : e ≤ n + 1)
    (hwidth : ∀ i : Fin 22, (d.stacks i).length ≤ W) :
    ParameterUnaryProgram.bound (unaryInput (extended d)) ≤
      128 * (6 * n + 6) * (W + 1) := by
  have hvalues : ParameterUnaryProgram.valueSum (unaryInput (extended d)) + 1 ≤
      6 * n + 6 := by
    change toNat (d.stacks 0) + toNat (d.stacks 6) + toNat (d.stacks 12) + 1 ≤ _
    rw [hn, he, h4]
    omega
  have hlength : ParameterUnaryProgram.maxLength (unaryInput (extended d)) ≤ W := by
    change max (d.stacks 0).length (max (d.stacks 6).length (d.stacks 12).length) ≤ _
    exact max_le (hwidth 0) (max_le (hwidth 6) (hwidth 12))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 128 hvalues) (Nat.add_le_add_right hlength 1)

private theorem materialized (n e degree : ℕ) (d : ParameterScheduleProgram.Data)
    (hn : toNat (d.stacks 0) = n) (he : toNat (d.stacks 6) = e)
    (hd : toNat (d.stacks 10) = degree) (h4 : toNat (d.stacks 12) = 4 * e) :
    Result n e degree (completed (extended d)) := by
  refine ⟨hn, he, hd, h4, ?_, ?_, ?_⟩
  · change SubexpClauseMastersProgram.unary (d.stacks 0) = List.replicate n true
    rw [SubexpClauseMastersProgram.unary, SubexpParameterProgram.value_eq_toNat, hn]
  · change false :: SubexpClauseMastersProgram.unary (d.stacks 6) =
      false :: List.replicate e true
    rw [SubexpClauseMastersProgram.unary, SubexpParameterProgram.value_eq_toNat, he]
  · change false :: SubexpClauseMastersProgram.unary (d.stacks 12) =
      false :: List.replicate (4 * e) true
    rw [SubexpClauseMastersProgram.unary, SubexpParameterProgram.value_eq_toNat, h4]

theorem source_correct (p : Program 8 22 l) (ell degree : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (hbin : BinarySpec p ell degree T) (hsmall : ∀ n, ell n ≤ n + 1) (input : List Bool) :
    ∃ a : ParameterPreparationProgram.Data,
      RunsIn (program p) (timeBound T (toNat input) input.length)
        (initial (program p) input) (a.withPC none) ∧
      Result (toNat input) (ell (toNat input)) (degree (toNat input)) a := by
  obtain ⟨d, ⟨ts, hts, hs⟩, hn, he, hd, h4, hw⟩ := hbin.run input
  have hbits := trace_dataBits p hs
  rw [initial_dataBits] at hbits
  have htotal : stackBits d.stacks ≤ input.length + T (toNat input) input.length :=
    hbits.trans (Nat.add_le_add_left hts _)
  have hwidth (i : Fin 22) : (d.stacks i).length ≤ input.length + T (toNat input) input.length :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le ((d.stacks j).length))
      (Finset.mem_univ i) : (d.stacks i).length ≤ stackBits d.stacks).trans htotal
  change Trace p ts ((StructuredProgram.ioState p.inputStack input).withPC (some p.entry))
    (d.withPC none) at hs
  rw [hbin.inputStack] at hs
  have hsCall := eval_call_lifted p id scheduleStacks (StructuredProgram.ioState (0 : Fin 25) [])
    Function.injective_id scheduleStacks.injective
    (a := StructuredProgram.ioState (ParameterScheduleProgram.low 0) input) (b := d) hs
  rw [embed_schedule, embed_schedule, extended_initial] at hsCall
  obtain ⟨tu, htu, huCall⟩ := ParameterUnaryProgram.lifted_execution unaryRegisters unaryStacks
    unaryRegisters.injective unaryStacks.injective (extended d) (unaryInput (extended d))
    (unary_ready d hw)
  rw [embed_unary_input, embed_unary_output] at huCall
  have hbound := unary_cost _ _ _ d hn he h4 (hsmall _) hwidth
  refine ⟨completed (extended d), ⟨ts + tu + 1, ?_, compiled_halt_trace
    (hsCall.seq huCall) (0 : Fin 25) 24⟩, materialized _ _ _ d hn he hd h4⟩
  dsimp only [timeBound]
  omega

end Sudoku.Frontier.RawUnary
