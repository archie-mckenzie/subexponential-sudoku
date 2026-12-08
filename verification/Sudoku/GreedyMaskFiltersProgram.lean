import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Basic

/-!
# A finite bit program for the greedy candidate-mask predicate

Three equally sized input masks encode the accepted elements, a candidate
row, and the rejected elements. This actual finite program consumes the
three masks and emits whether the row includes every accepted element and
avoids every rejected element. Its exact instruction trace is linear in
mask width. It is a subroutine; the surrounding family-record filter and
greedy loop are not supplied by this theorem.
-/

namespace Sudoku.GreedyMaskFiltersProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

def compatibleBit (a x r : Bool) : Bool := !((a && !x) || (x && r))

def compatible : List Bool → List Bool → List Bool → Bool
  | [], [], [] => true
  | a :: as, x :: xs, r :: rs => compatibleBit a x r && compatible as xs rs
  | _, _, _ => false

/-- Registers 0--2 contain the current bits, 3--4 presence flags,
5--6 scratch bits, and 7 the accumulated predicate. -/
def program : Program 8 4 13 where
  inputStack := 0
  outputStack := 3
  entry := 0
  code := ![.set 7 true 1, .pop 0 0 3 2, .branch 3 3 11,
    .pop 1 1 4 4, .pop 2 2 4 5, .bnot 5 1 6, .band 5 0 5 7,
    .band 6 1 2 8, .bor 5 5 6 9, .bnot 5 5 10, .band 7 7 5 1,
    .push 3 7 12, .halt]

def cfg (q : Fin 13) (regs : Fin 8 → Bool) (a x r out : List Bool) : Cfg 8 4 13 :=
  ⟨some q, regs, ![a, x, r, out]⟩

def afterBit (regs : Fin 8 → Bool) (a x r : Bool) : Fin 8 → Bool :=
  ![a, x, r, true, true, compatibleBit a x r, x && r,
    regs 7 && compatibleBit a x r]

def final (regs : Fin 8 → Bool) (out : List Bool) : Cfg 8 4 13 :=
  ⟨none, readRegs regs 0 3 none, ![[], [], [], regs 7 :: out]⟩

theorem one_bit_trace (regs : Fin 8 → Bool) (a x r : Bool)
    (as xs rs out : List Bool) :
    Trace program 10 (cfg 1 regs (a :: as) (x :: xs) (r :: rs) out)
      (cfg 1 (afterBit regs a x r) as xs rs out) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, program, execInstr, cfg, readRegs,
    afterBit, compatibleBit]
  constructor
  · funext i
    fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp

theorem exit_trace (regs : Fin 8 → Bool) (out : List Bool) :
    Trace program 4 (cfg 1 regs [] [] [] out) (final regs out) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, program, execInstr, cfg, final, readRegs]
  congr 2
  funext i
  fin_cases i <;> simp

/-- This is an exact execution trace, not a charge assigned to a semantic
predicate. All ten Boolean/stack instructions for each position are counted. -/
theorem loop_trace (a x r out : List Bool) (regs : Fin 8 → Bool)
    (hx : x.length = a.length) (hr : r.length = a.length) :
    ∃ e : Cfg 8 4 13,
      Trace program (10 * a.length + 4) (cfg 1 regs a x r out) e ∧
      e.pc = none ∧ e.stacks 0 = [] ∧ e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      e.stacks 3 = (regs 7 && compatible a x r) :: out := by
  induction a generalizing x r regs with
  | nil =>
    have hxe : x = [] := List.length_eq_zero_iff.mp hx
    have hre : r = [] := List.length_eq_zero_iff.mp hr
    subst x; subst r
    refine ⟨final regs out, exit_trace regs out, rfl, rfl, rfl, rfl, ?_⟩
    simp [final, compatible]
  | cons av as ih =>
    cases x with
    | nil => simp at hx
    | cons xv xs =>
      cases r with
      | nil => simp at hr
      | cons rv rs =>
        obtain ⟨e, he, hp, h0, h1, h2, h3⟩ :=
          ih xs rs (afterBit regs av xv rv) (by simpa using hx) (by simpa using hr)
        refine ⟨e, ?_, hp, h0, h1, h2, ?_⟩
        · have h := (one_bit_trace regs av xv rv as xs rs out).trans he
          simpa [List.length_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using h
        · simpa [afterBit, compatible, Bool.and_assoc] using h3

theorem start_step (regs : Fin 8 → Bool) (a x r out : List Bool) :
    step program (cfg 0 regs a x r out) =
      some (cfg 1 (Function.update regs 7 true) a x r out) := rfl

/-- The complete fixed program consumes its three scratch input masks and
puts the correct predicate bit on the output stack in `10*width+5` steps. -/
theorem predicate_trace (a x r out : List Bool) (regs : Fin 8 → Bool)
    (hx : x.length = a.length) (hr : r.length = a.length) :
    ∃ e : Cfg 8 4 13,
      Trace program (10 * a.length + 5) (cfg 0 regs a x r out) e ∧
      e.pc = none ∧ e.stacks 0 = [] ∧ e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      e.stacks 3 = compatible a x r :: out := by
  obtain ⟨e, he, hp, h0, h1, h2, h3⟩ :=
    loop_trace a x r out (Function.update regs 7 true) hx hr
  refine ⟨e, ?_, hp, h0, h1, h2, ?_⟩
  · simpa [Nat.add_assoc] using Computation.Trace.cons (start_step regs a x r out) he
  · simpa using h3

/-- The source trace compiles to an actual finite primitive-machine run.
The preloaded input configuration is the subroutine boundary; producing
its three masks is charged by the caller, not assumed free here. -/
theorem predicate_primitive (a x r out : List Bool) (regs : Fin 8 → Bool)
    (hx : x.length = a.length) (hr : r.length = a.length) :
    ∃ e : Cfg 8 4 13,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (10 * a.length + 5))
        (primitiveCfg program (cfg 0 regs a x r out)) (primitiveCfg program e) ∧
      e.pc = none ∧ e.stacks 3 = compatible a x r :: out := by
  obtain ⟨e, he, hp, _, _, _, hout⟩ := predicate_trace a x r out regs hx hr
  exact ⟨e, primitive_trace program he, hp, hout⟩

theorem compatible_ofFn {n : ℕ} (a x r : Fin n → Bool) :
    compatible (List.ofFn a) (List.ofFn x) (List.ofFn r) = true ↔
      ∀ i, (a i = true → x i = true) ∧ (x i = true → r i = false) := by
  induction n with
  | zero => simp [compatible]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [compatible, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    apply and_congr_left
    intro _
    cases ha : a 0 <;> cases hx : x 0 <;> cases hr : r 0 <;> simp [compatibleBit]

def mask {n : ℕ} (s : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ s))

/-- The bit predicate is exactly the candidate-pool condition in the
greedy container construction. -/
theorem compatible_mask_iff {n : ℕ} (accepted row rejected : Finset (Fin n)) :
    compatible (mask accepted) (mask row) (mask rejected) = true ↔
      accepted ⊆ row ∧ Disjoint row rejected := by
  rw [mask, mask, mask, compatible_ofFn]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h
    exact ⟨fun i hi => (h i).1 hi,
      Finset.disjoint_left.mpr (fun i hi hri => (h i).2 hi hri)⟩
  · rintro ⟨ha, hr⟩ i
    exact ⟨fun hi => ha hi, fun hi => Finset.disjoint_left.mp hr hi⟩

end Sudoku.GreedyMaskFiltersProgram
