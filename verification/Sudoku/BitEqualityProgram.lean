import Sudoku.BitEqualityMachine
import OAI.Algorithms.SubexponentialSAT.BinaryPrograms

/-!
# Equality implemented by a fixed bit program

Each source transition is one Boolean gate, register operation, or Boolean
stack operation. The program has eight Boolean registers, three stacks and
fourteen fixed labels, independently of input lengths. These are subroutine
traces with operands already on their designated stacks; representation
construction is not silently charged as a constant-time initialization.
-/

namespace Sudoku.BitEqualityProgram

open OAI.Algorithms.SubexponentialSAT
open Computation
open BitEqualityMachine (equalBits equalBits_eq_decide)

abbrev Regs := Fin 8 → Bool
abbrev Config := BitProgram.Cfg 8 3 14

/-- Registers: accumulator, left/right bits, left/right presence, two
temporaries, and the continue flag. -/
def program : BitProgram.Program 8 3 14 where
  inputStack := 0
  outputStack := 2
  entry := 13
  code q := match q.val with
    | 0 => .pop 0 1 3 1
    | 1 => .pop 1 2 4 2
    | 2 => .bor 7 3 4 3
    | 3 => .branch 7 4 11
    | 4 => .bxor 5 3 4 5
    | 5 => .bnot 5 5 6
    | 6 => .bxor 6 1 2 7
    | 7 => .bnot 6 6 8
    | 8 => .band 5 5 6 9
    | 9 => .band 0 0 5 10
    | 10 => .goto 0
    | 11 => .push 2 0 12
    | 12 => .halt
    | _ => .set 0 true 0

abbrev stackState := BinaryPrograms.Add.stackState

def cfg (pc : Option (Fin 14)) (r : Regs) (xs ys out : List Bool) : Config :=
  ⟨pc, r, stackState xs ys out⟩

def readRegisters (r : Regs) (a b : Option Bool) : Regs :=
  let rr := BitProgram.readRegs (BitProgram.readRegs r 1 3 a) 2 4 b
  Function.update rr 7 (rr 3 || rr 4)

def roundRegisters (r : Regs) (a b : Option Bool) : Regs :=
  let rr := readRegisters r a b
  let rp := Function.update rr 5 (rr 3 ^^ rr 4)
  let rn := Function.update rp 5 (!(rp 5))
  let rv := Function.update rn 6 (rn 1 ^^ rn 2)
  let re := Function.update rv 6 (!(rv 6))
  let rb := Function.update re 5 (re 5 && re 6)
  Function.update rb 0 (rb 0 && rb 5)

@[simp] theorem roundRegisters_acc (r : Regs) (a b : Option Bool) :
    roundRegisters r a b 0 = (r 0 && decide (a = b)) := by
  cases a with
  | none => cases b <;> simp [roundRegisters, readRegisters, BitProgram.readRegs]
  | some a =>
    cases b with
    | none => simp [roundRegisters, readRegisters, BitProgram.readRegs]
    | some b => cases a <;> cases b <;>
      simp [roundRegisters, readRegisters, BitProgram.readRegs]

theorem round_left (r : Regs) (a : Bool) (xs ys out : List Bool) :
    Trace (BitProgram.step program) 11
      (cfg (some 0) r (a :: xs) ys out)
      (cfg (some 0) (roundRegisters r (some a) ys.head?) xs ys.tail out) := by
  apply Trace.of_iterate
  cases ys <;>
    simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
      program, cfg, roundRegisters, readRegisters, BitProgram.readRegs]

theorem round_right (r : Regs) (b : Bool) (ys out : List Bool) :
    Trace (BitProgram.step program) 11
      (cfg (some 0) r [] (b :: ys) out)
      (cfg (some 0) (roundRegisters r none (some b)) [] ys out) := by
  apply Trace.of_iterate
  simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
    program, cfg, roundRegisters, readRegisters, BitProgram.readRegs]

theorem finish (r : Regs) (out : List Bool) :
    Trace (BitProgram.step program) 6 (cfg (some 0) r [] [] out)
      (cfg none (readRegisters r none none) [] [] (r 0 :: out)) := by
  apply Trace.of_iterate
  simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
    program, cfg, readRegisters, BitProgram.readRegs]

theorem run_right (r : Regs) (ys out : List Bool) :
    ∃ rf : Regs, BitProgram.RunsIn program (11 * (ys.length + 1))
      (cfg (some 0) r [] ys out)
      (cfg none rf [] [] ((r 0 && equalBits [] ys) :: out)) := by
  induction ys generalizing r with
  | nil =>
    refine ⟨readRegisters r none none, ?_⟩
    simpa [equalBits] using
      (show BitProgram.RunsIn program 11 (cfg (some 0) r [] [] out)
        (cfg none (readRegisters r none none) [] [] (r 0 :: out)) from
        ⟨6, by decide, finish r out⟩)
  | cons b ys ih =>
    obtain ⟨rf, hr⟩ := ih (roundRegisters r none (some b))
    have hs : BitProgram.RunsIn program 11
        (cfg (some 0) r [] (b :: ys) out)
        (cfg (some 0) (roundRegisters r none (some b)) [] ys out) :=
      ⟨11, le_rfl, round_right r b ys out⟩
    refine ⟨rf, ?_⟩
    have ht := hs.trans hr
    have hcost : 11 + 11 * (ys.length + 1) = 11 * ((b :: ys).length + 1) := by simp; omega
    rw [hcost] at ht
    simpa [equalBits] using ht

/-- The complete source execution consumes both inputs and emits the
correct equality bit, with a linear instruction bound. -/
theorem run (r : Regs) (xs ys out : List Bool) :
    ∃ rf : Regs, BitProgram.RunsIn program (11 * (max xs.length ys.length + 1))
      (cfg (some 0) r xs ys out)
      (cfg none rf [] [] ((r 0 && equalBits xs ys) :: out)) := by
  induction xs generalizing r ys with
  | nil => simpa using run_right r ys out
  | cons a xs ih =>
    obtain ⟨rf, hr⟩ := ih (roundRegisters r (some a) ys.head?) ys.tail
    have hs : BitProgram.RunsIn program 11
        (cfg (some 0) r (a :: xs) ys out)
        (cfg (some 0) (roundRegisters r (some a) ys.head?) xs ys.tail out) :=
      ⟨11, le_rfl, round_left r a xs ys out⟩
    refine ⟨rf, ?_⟩
    have ht := hs.trans hr
    have hcost : 11 + 11 * (max xs.length ys.tail.length + 1) =
        11 * (max (a :: xs).length ys.length + 1) := by
      cases ys <;> simp [max_add_add_right] <;> omega
    rw [hcost] at ht
    cases ys <;> simpa [equalBits, Bool.and_assoc] using ht

theorem run_value (xs ys : List Bool) :
    ∃ rf : Regs, BitProgram.RunsIn program (11 * (max xs.length ys.length + 1))
      (cfg (some 0) (fun i => decide (i = 0)) xs ys [])
      (cfg none rf [] [] [decide (xs = ys)]) := by
  simpa [equalBits_eq_decide] using run (fun i => decide (i = 0)) xs ys []

/-- The declared entry point initializes the accumulator itself. No caller
assumption about register values is required. -/
theorem entry_correct (r : Regs) (xs ys : List Bool) :
    ∃ rf : Regs, BitProgram.RunsIn program (12 * (max xs.length ys.length + 1))
      (cfg (some program.entry) r xs ys [])
      (cfg none rf [] [] [decide (xs = ys)]) := by
  obtain ⟨rf, hr⟩ := run (Function.update r 0 true) xs ys []
  have hs : BitProgram.RunsIn program 1
      (cfg (some program.entry) r xs ys [])
      (cfg (some 0) (Function.update r 0 true) xs ys []) := by
    refine ⟨1, le_rfl, Trace.cons ?_ (Trace.refl _)⟩
    rfl
  refine ⟨rf, ?_⟩
  have ht := hs.trans hr
  have hc : 1 + 11 * (max xs.length ys.length + 1) ≤
      12 * (max xs.length ys.length + 1) := by omega
  simpa [equalBits_eq_decide] using ht.mono hc

/-- The fixed compiler turns the source execution into an actual primitive
binary-tape execution. The compilation factor is fixed once for this program,
independently of either operand or its width. -/
theorem primitive_value (xs ys : List Bool) :
    ∃ rf : Regs, RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (11 * (max xs.length ys.length + 1)))
      (BitProgram.primitiveCfg program
        (cfg (some 0) (fun i => decide (i = 0)) xs ys []))
      (BitProgram.primitiveCfg program
        (cfg none rf [] [] [decide (xs = ys)])) := by
  obtain ⟨rf, hr⟩ := run_value xs ys
  exact ⟨rf, BitProgram.primitive_execution program hr⟩

/-- An actual primitive-tape trace from the declared equality entry point. -/
theorem primitive_entry (r : Regs) (xs ys : List Bool) :
    ∃ rf : Regs, RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (12 * (max xs.length ys.length + 1)))
      (BitProgram.primitiveCfg program (cfg (some program.entry) r xs ys []))
      (BitProgram.primitiveCfg program (cfg none rf [] [] [decide (xs = ys)])) := by
  obtain ⟨rf, hr⟩ := entry_correct r xs ys
  exact ⟨rf, BitProgram.primitive_execution program hr⟩

end Sudoku.BitEqualityProgram
