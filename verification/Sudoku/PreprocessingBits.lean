import OAI.Algorithms.SubexponentialSAT.BinaryPrograms
import OAI.Algorithms.SubexponentialSAT.SubexpGuardProgram

/-!
# Executing preprocessing operations on Boolean stacks

The set operations below have fixed finite instruction tables. Their bounds
are obtained from actual instruction traces and the existing primitive-tape
compiler, rather than assigning a charge to a mathematical set function.
Union and difference require equally wide incidence words. Arithmetic uses
the upstream bit programs, whose widths and values are data, not control.
-/

namespace Sudoku.PreprocessingBits

open OAI.Algorithms.SubexponentialSAT
open Computation

inductive Gate where
  | union
  | difference
  deriving DecidableEq

def gate : Gate → Bool → Bool → Bool
  | .union, a, b => a || b
  | .difference, a, b => a && !b

abbrev Regs := Fin 5 → Bool

/-- Two input stacks, one result stack, and five one-bit registers. -/
def program (g : Gate) : BitProgram.Program 5 3 8 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 2 1
    | 1 => .pop 1 1 3 2
    | 2 => .branch 2 3 7
    | 3 => .branch 3 4 7
    | 4 => match g with
      | .union => .bor 4 0 1 6
      | .difference => .bnot 4 1 5
    | 5 => .band 4 0 4 6
    | 6 => .push 2 4 0
    | _ => .halt

def stackState (xs ys out : List Bool) (k : Fin 3) : List Bool :=
  if k = 0 then xs else if k = 1 then ys else out

def cfg (pc : Option (Fin 8)) (r : Regs) (xs ys out : List Bool) :
    BitProgram.Cfg 5 3 8 := ⟨pc, r, stackState xs ys out⟩

@[simp] theorem stacks_zero (xs ys out : List Bool) : stackState xs ys out 0 = xs := rfl
@[simp] theorem stacks_one (xs ys out : List Bool) : stackState xs ys out 1 = ys := rfl
@[simp] theorem stacks_two (xs ys out : List Bool) : stackState xs ys out 2 = out := rfl

@[simp] theorem update_left (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 0 next = stackState next ys out := by
  funext k
  fin_cases k <;> simp [stackState]

@[simp] theorem update_right (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 1 next = stackState xs next out := by
  funext k
  fin_cases k <;> simp [stackState]

@[simp] theorem update_output (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 2 next = stackState xs ys next := by
  funext k
  fin_cases k <;> simp [stackState]

def readRegs (r : Regs) (a b : Option Bool) : Regs :=
  BitProgram.readRegs (BitProgram.readRegs r 0 2 a) 1 3 b

def roundRegs (g : Gate) (r : Regs) (a b : Bool) : Regs :=
  Function.update (readRegs r (some a) (some b)) 4 (gate g a b)

theorem round (g : Gate) (r : Regs) (a b : Bool) (xs ys out : List Bool) :
    BitProgram.RunsIn (program g) 7
      (cfg (some 0) r (a :: xs) (b :: ys) out)
      (cfg (some 0) (roundRegs g r a b) xs ys (gate g a b :: out)) := by
  cases g with
  | union =>
    refine ⟨6, by decide, ?_⟩
    apply Trace.of_iterate
    simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
      program, cfg, roundRegs, readRegs, BitProgram.readRegs, gate]
  | difference =>
    refine ⟨7, le_rfl, ?_⟩
    apply Trace.of_iterate
    simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
      program, cfg, roundRegs, readRegs, BitProgram.readRegs, gate]

theorem finish (g : Gate) (r : Regs) (out : List Bool) :
    BitProgram.Trace (program g) 4 (cfg (some 0) r [] [] out)
      (cfg none (readRegs r none none) [] [] out) := by
  apply Trace.of_iterate
  simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
    program, cfg, readRegs, BitProgram.readRegs]

/-- Every loop consumes a bit from both incidence words. -/
theorem run (g : Gate) (r : Regs) (xs ys out : List Bool)
    (hwidth : xs.length = ys.length) :
    ∃ rf : Regs, BitProgram.RunsIn (program g) (7 * xs.length + 4)
      (cfg (some 0) r xs ys out)
      (cfg none rf [] [] ((List.zipWith (gate g) xs ys).reverse ++ out)) := by
  induction xs generalizing r ys out with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hwidth.symm
    subst ys
    exact ⟨readRegs r none none, ⟨4, by simp, by simpa using finish g r out⟩⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp at hwidth
    | cons b ys =>
      have hw : xs.length = ys.length := by simpa using hwidth
      obtain ⟨rf, hr⟩ := ih (roundRegs g r a b) ys (gate g a b :: out) hw
      refine ⟨rf, ?_⟩
      have h := (round g r a b xs ys out).trans hr
      convert h using 1 <;> simp [List.reverse_cons, List.append_assoc] <;> omega

/-- The measured primitive execution is a corollary of the fixed compiler.
The coefficient depends on the finite program only, not either input word. -/
theorem primitive_correct (g : Gate) (xs ys : List Bool)
    (hwidth : xs.length = ys.length) :
    ∃ rf : Regs, RunsIn (BitProgram.primitive (program g)).step
      (BitProgram.primitiveOverhead (program g) * (7 * xs.length + 4))
      (BitProgram.primitiveCfg (program g) (cfg (some 0) (fun _ => false) xs ys []))
      (BitProgram.primitiveCfg (program g)
        (cfg none rf [] [] (List.zipWith (gate g) xs ys).reverse)) := by
  obtain ⟨rf, hr⟩ := run g (fun _ => false) xs ys [] hwidth
  refine ⟨rf, ?_⟩
  simpa using BitProgram.primitive_execution (program g) hr

/-- Bitwise difference is the Boolean membership predicate of set difference. -/
theorem difference_truth (a b : Bool) : gate .difference a b = true ↔ a = true ∧ b = false := by
  cases a <;> cases b <;> decide

/-- Bitwise union is the Boolean membership predicate of set union. -/
theorem union_truth (a b : Bool) : gate .union a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

/-- Reverse the pushed result using a measured transfer routine, so the
output word uses the same coordinate order as its inputs. -/
def wordProgram (g : Gate) : BitProgram.Program 5 3 12 :=
  ProgramLinking.link (program g)
    (StackRoutines.transferProgram (2 : Fin 3) 0 (0 : Fin 5) 2)

theorem word_run (g : Gate) (r : Regs) (xs ys : List Bool)
    (hwidth : xs.length = ys.length) :
    ∃ rf : Regs, BitProgram.RunsIn (wordProgram g) (12 * (xs.length + 1))
      ⟨some 0, r, stackState xs ys []⟩
      ⟨none, rf, stackState (List.zipWith (gate g) xs ys) [] []⟩ := by
  obtain ⟨rf, hr⟩ := run g r xs ys [] hwidth
  let word := List.zipWith (gate g) xs ys
  let reverseProgram := StackRoutines.transferProgram (2 : Fin 3) 0 (0 : Fin 5) 2
  have ht := StackRoutines.transferProgram_trace (2 : Fin 3) 0 (0 : Fin 5) 2
    (by decide) (by decide) rf (stackState [] [] word.reverse)
  have hh := StackRoutines.halt_after_trace reverseProgram ht 3 rfl rfl
  have hs : BitProgram.RunsIn reverseProgram (3 * word.length + 3)
      (ProgramLinking.enter reverseProgram (cfg none rf [] [] word.reverse))
      ⟨none, BitProgram.readRegs rf 0 2 none, stackState word [] []⟩ := by
    refine ⟨3 * word.reverse.length + 2 + 1, by simp, ?_⟩
    simpa [StackRoutines.transferResult, StackRoutines.transferStacks,
      ProgramLinking.enter, cfg, reverseProgram, StackRoutines.transferProgram] using hh
  have hr' : BitProgram.RunsIn (program g) (7 * xs.length + 4)
      (cfg (some 0) r xs ys []) (cfg none rf [] [] word.reverse) := by
    simpa [word] using hr
  have hc := ProgramLinking.link_runsIn (program g) reverseProgram hr' rfl hs
  have hlen : word.length ≤ xs.length := by simp [word, List.length_zipWith]
  refine ⟨BitProgram.readRegs rf 0 2 none, ?_⟩
  apply RunsIn.mono ?_ (show 7 * xs.length + 4 + (3 * word.length + 3) ≤
      12 * (xs.length + 1) by omega)
  simpa [wordProgram, reverseProgram, ProgramLinking.relabelCfg,
    ProgramLinking.relocatePc, StackRoutines.transferProgram, cfg] using hc

theorem word_primitive_correct (g : Gate) (xs ys : List Bool)
    (hwidth : xs.length = ys.length) :
    ∃ rf : Regs, RunsIn (BitProgram.primitive (wordProgram g)).step
      (BitProgram.primitiveOverhead (wordProgram g) * (12 * (xs.length + 1)))
      (BitProgram.primitiveCfg (wordProgram g)
        ⟨some 0, (fun _ => false), stackState xs ys []⟩)
      (BitProgram.primitiveCfg (wordProgram g)
        ⟨none, rf, stackState (List.zipWith (gate g) xs ys) [] []⟩) := by
  obtain ⟨rf, hr⟩ := word_run g (fun _ => false) xs ys hwidth
  exact ⟨rf, BitProgram.primitive_execution _ hr⟩

/-- A fixed-width set representation with an explicitly supplied indexing.
No noncomputable finite-type equivalence occurs in this representation. -/
def mask {U : Type*} [DecidableEq U] {n : ℕ} (index : Fin n → U)
    (s : Finset U) : List Bool := List.ofFn (fun i => decide (index i ∈ s))

@[simp] theorem mask_length {U : Type*} [DecidableEq U] {n : ℕ}
    (index : Fin n → U) (s : Finset U) : (mask index s).length = n := by
  simp [mask]

theorem mask_difference {U : Type*} [DecidableEq U] {n : ℕ}
    (index : Fin n → U) (s t : Finset U) :
    List.zipWith (gate .difference) (mask index s) (mask index t) = mask index (s \ t) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [mask, gate, List.getElem_zipWith]

theorem mask_union {U : Type*} [DecidableEq U] {n : ℕ}
    (index : Fin n → U) (s t : Finset U) :
    List.zipWith (gate .union) (mask index s) (mask index t) = mask index (s ∪ t) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [mask, gate, List.getElem_zipWith]

/-- The existing finite-control adder supplies an actual primitive execution
and an exact integer-value specification; it handles unequal input widths. -/
theorem addition_primitive_correct (xs ys : List Bool) :
    ∃ rf : BinaryPrograms.Add.Regs, ∃ output : List Bool,
      BinaryArithmetic.toNat output = BinaryArithmetic.toNat xs + BinaryArithmetic.toNat ys ∧
      RunsIn (BitProgram.primitive BinaryPrograms.Add.littleEndianProgram).step
        (BitProgram.primitiveOverhead BinaryPrograms.Add.littleEndianProgram *
          (16 * (max xs.length ys.length + 1)))
        (BitProgram.primitiveCfg BinaryPrograms.Add.littleEndianProgram
          ⟨some 0, (fun _ => false), BinaryPrograms.Add.stackState xs ys []⟩)
        (BitProgram.primitiveCfg BinaryPrograms.Add.littleEndianProgram
          ⟨none, rf, BinaryPrograms.Add.stackState output [] []⟩) :=
  BinaryPrograms.Add.primitive_value xs ys

/-- Comparison also runs as a fixed program; leading zeroes are permitted. -/
theorem comparison_primitive_correct (xs ys : List Bool) :
    ∃ rf : Fin 8 → Bool,
      RunsIn (BitProgram.primitive SubexpGuardProgram.Compare.program).step
        (BitProgram.primitiveOverhead SubexpGuardProgram.Compare.program *
          (10 * max xs.length ys.length + 6))
        (BitProgram.primitiveCfg SubexpGuardProgram.Compare.program
          (SubexpGuardProgram.Compare.cfg (some SubexpGuardProgram.Compare.program.entry)
            (fun _ => false) xs ys))
        (BitProgram.primitiveCfg SubexpGuardProgram.Compare.program
          (SubexpGuardProgram.Compare.cfg none rf [] [])) ∧
      (rf 0 = true ↔ BinaryArithmetic.toNat xs < BinaryArithmetic.toNat ys) := by
  obtain ⟨rf, ht, hvalue⟩ := SubexpGuardProgram.Compare.run (fun _ => false) xs ys
  exact ⟨rf, BitProgram.primitive_execution _ ⟨_, le_rfl, ht⟩, hvalue⟩

end Sudoku.PreprocessingBits
