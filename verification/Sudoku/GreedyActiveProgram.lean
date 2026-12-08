import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import OAI.Algorithms.SubexponentialSAT.StackRoutines
import OAI.Algorithms.SubexponentialSAT.ProgramLinking
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Basic

/-!
# A runtime-indexed insertion routine for greedy active vertices

The selected coordinate is supplied as a unary word, and the accepted set
as an incidence word. This fixed program replaces the selected bit by true.
It is a measured component of the active-vertex computation; membership in
the canonical family and enumeration of all vertices are separate routines.
-/

namespace Sudoku.GreedyActiveProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

abbrev Regs := Fin 5 → Bool

/-- Stack 0 contains a disposable copy of the accepted-set mask, stack 2
the unary coordinate, and stack 1 accumulates the reversed updated word. -/
def insertionProgram : Program 5 3 11 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code := ![.set 4 true 1, .pop 2 2 3 2, .branch 3 3 5,
    .pop 0 0 1 4, .push 1 0 1, .pop 0 0 1 6, .push 1 4 7,
    .pop 0 0 1 8, .branch 1 9 10, .push 1 0 7, .halt]

def stackWords (mask index output : List Bool) : Fin 3 → List Bool :=
  ![mask, output, index]

def cfg (q : Option (Fin 11)) (r : Regs) (mask index output : List Bool) :
    Cfg 5 3 11 := ⟨q, r, stackWords mask index output⟩

def prefixRegs (r : Regs) (bit counterBit : Bool) : Regs :=
  readRegs (readRegs r 2 3 (some counterBit)) 0 1 (some bit)

theorem prefix_step (r : Regs) (bit counterBit : Bool)
    (mask index output : List Bool) :
    Trace insertionProgram 4 (cfg (some 1) r (bit :: mask) (counterBit :: index) output)
      (cfg (some 1) (prefixRegs r bit counterBit) mask index (bit :: output)) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, insertionProgram, execInstr,
    cfg, stackWords, prefixRegs, readRegs]
  funext i
  fin_cases i <;> simp

theorem tail_step (r : Regs) (bit : Bool) (mask output : List Bool) :
    Trace insertionProgram 3 (cfg (some 7) r (bit :: mask) [] output)
      (cfg (some 7) (readRegs r 0 1 (some bit)) mask [] (bit :: output)) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, insertionProgram, execInstr,
    cfg, stackWords, readRegs]
  funext i
  fin_cases i <;> simp

theorem tail_finish (r : Regs) (output : List Bool) :
    Trace insertionProgram 3 (cfg (some 7) r [] [] output)
      (cfg none (readRegs r 0 1 none) [] [] output) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, insertionProgram, execInstr,
    cfg, stackWords, readRegs]

theorem tail_trace (r : Regs) (mask output : List Bool) :
    ∃ rf, Trace insertionProgram (3 * mask.length + 3)
      (cfg (some 7) r mask [] output)
      (cfg none rf [] [] (mask.reverse ++ output)) := by
  induction mask generalizing r output with
  | nil => exact ⟨readRegs r 0 1 none, tail_finish r output⟩
  | cons bit mask ih =>
    obtain ⟨rf, hr⟩ := ih (readRegs r 0 1 (some bit)) (bit :: output)
    refine ⟨rf, ?_⟩
    have h := (tail_step r bit mask output).trans hr
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem selected_step (r : Regs) (bit : Bool) (tail output : List Bool)
    (htrue : r 4 = true) :
    Trace insertionProgram 4 (cfg (some 1) r (bit :: tail) [] output)
      (cfg (some 7) (readRegs (readRegs r 2 3 none) 0 1 (some bit))
        tail [] (true :: output)) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, insertionProgram, execInstr,
    cfg, stackWords, readRegs, htrue]
  funext i
  fin_cases i <;> simp

/-- The bound counts the four actual instructions per skipped coordinate,
the selected-bit update, and all instructions copying the remaining mask. -/
theorem insertion_loop_trace (r : Regs) (before index : List Bool)
    (selected : Bool) (tail output : List Bool) (hindex : index.length = before.length)
    (htrue : r 4 = true) :
    ∃ rf, Trace insertionProgram (4 * before.length + 3 * tail.length + 7)
      (cfg (some 1) r (before ++ selected :: tail) index output)
      (cfg none rf [] [] ((before ++ true :: tail).reverse ++ output)) := by
  induction before generalizing r index output with
  | nil =>
    have hi : index = [] := List.length_eq_zero_iff.mp hindex
    subst index
    obtain ⟨rf, hr⟩ := tail_trace
      (readRegs (readRegs r 2 3 none) 0 1 (some selected)) tail (true :: output)
    refine ⟨rf, ?_⟩
    have h := (selected_step r selected tail output htrue).trans hr
    convert h using 1 <;> simp [List.reverse_cons, List.append_assoc] <;> omega
  | cons bit before ih =>
    cases index with
    | nil => simp at hindex
    | cons counterBit index =>
      have hi : index.length = before.length := by simpa using hindex
      have ht : prefixRegs r bit counterBit 4 = true := by simp [prefixRegs, readRegs, htrue]
      obtain ⟨rf, hr⟩ := ih (prefixRegs r bit counterBit) index (bit :: output) hi ht
      refine ⟨rf, ?_⟩
      have h := (prefix_step r bit counterBit (before ++ selected :: tail) index output).trans hr
      simpa [List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem insertion_trace (r : Regs) (before index : List Bool)
    (selected : Bool) (tail : List Bool) (hindex : index.length = before.length) :
    ∃ rf, Trace insertionProgram (4 * before.length + 3 * tail.length + 8)
      (cfg (some insertionProgram.entry) r (before ++ selected :: tail) index [])
      (cfg none rf [] [] (before ++ true :: tail).reverse) := by
  obtain ⟨rf, hr⟩ := insertion_loop_trace (Function.update r 4 true)
    before index selected tail [] hindex (by simp)
  refine ⟨rf, ?_⟩
  have hs : step insertionProgram
      (cfg (some insertionProgram.entry) r (before ++ selected :: tail) index []) =
      some (cfg (some 1) (Function.update r 4 true)
        (before ++ selected :: tail) index []) := rfl
  have h := Computation.Trace.cons hs hr
  convert h using 1 <;> simp <;> omega

/-- The fixed compiler turns the measured insertion into primitive tape
steps; the multiplier depends only on this eleven-label program. -/
theorem insertion_primitive (r : Regs) (before index : List Bool)
    (selected : Bool) (tail : List Bool) (hindex : index.length = before.length) :
    ∃ rf, Computation.RunsIn (primitive insertionProgram).step
      (primitiveOverhead insertionProgram *
        (4 * before.length + 3 * tail.length + 8))
      (primitiveCfg insertionProgram
        (cfg (some insertionProgram.entry) r (before ++ selected :: tail) index []))
      (primitiveCfg insertionProgram
        (cfg none rf [] [] (before ++ true :: tail).reverse)) := by
  obtain ⟨rf, hr⟩ := insertion_trace r before index selected tail hindex
  exact ⟨rf, primitive_trace insertionProgram hr⟩

def restoreProgram : Program 5 3 4 := StackRoutines.transferProgram 1 0 0 1

@[simp] theorem stackWords_zero (mask index output : List Bool) :
    stackWords mask index output 0 = mask := rfl

@[simp] theorem stackWords_one (mask index output : List Bool) :
    stackWords mask index output 1 = output := rfl

@[simp] theorem stackWords_two (mask index output : List Bool) :
    stackWords mask index output 2 = index := rfl

@[simp] theorem update_stacks_zero (mask index output next : List Bool) :
    Function.update (stackWords mask index output) 0 next = stackWords next index output := by
  funext i
  fin_cases i <;> simp [stackWords]

@[simp] theorem update_stacks_one (mask index output next : List Bool) :
    Function.update (stackWords mask index output) 1 next = stackWords mask index next := by
  funext i
  fin_cases i <;> simp [stackWords]

@[simp] theorem update_stacks_two (mask index output next : List Bool) :
    Function.update (stackWords mask index output) 2 next = stackWords mask next output := by
  funext i
  fin_cases i <;> simp [stackWords]

/-- The complete insertion routine returns the updated word in forward
coordinate order on stack 0. -/
def wordProgram : Program 5 3 15 := ProgramLinking.link insertionProgram restoreProgram

theorem word_run (r : Regs) (before index : List Bool) (selected : Bool)
    (tail : List Bool) (hindex : index.length = before.length) :
    ∃ rf, RunsIn wordProgram (8 * ((before ++ selected :: tail).length + 1))
      ⟨some wordProgram.entry, r, stackWords (before ++ selected :: tail) index []⟩
      ⟨none, rf, stackWords (before ++ true :: tail) [] []⟩ := by
  obtain ⟨rf, hr⟩ := insertion_trace r before index selected tail hindex
  let word := before ++ true :: tail
  have ht := StackRoutines.transferProgram_trace (1 : Fin 3) 0 (0 : Fin 5) 1
    (by decide) (by decide) rf (stackWords [] [] word.reverse)
  have hh := StackRoutines.halt_after_trace restoreProgram ht 3 rfl rfl
  have hs : RunsIn restoreProgram (3 * word.length + 3)
      (ProgramLinking.enter restoreProgram (cfg none rf [] [] word.reverse))
      ⟨none, readRegs rf 0 1 none, stackWords word [] []⟩ := by
    refine ⟨3 * word.reverse.length + 2 + 1, by simp, ?_⟩
    simpa [restoreProgram, StackRoutines.transferResult,
      StackRoutines.transferStacks, ProgramLinking.enter, cfg] using hh
  have h := ProgramLinking.link_runsIn insertionProgram restoreProgram
    (show RunsIn insertionProgram (4 * before.length + 3 * tail.length + 8)
      (cfg (some insertionProgram.entry) r (before ++ selected :: tail) index [])
      (cfg none rf [] [] word.reverse) from ⟨_, le_rfl, hr⟩) rfl hs
  refine ⟨readRegs rf 0 1 none, ?_⟩
  apply Computation.RunsIn.mono ?_ (show 4 * before.length + 3 * tail.length + 8 +
      (3 * word.length + 3) ≤ 8 * ((before ++ selected :: tail).length + 1) by
        simp [word]; omega)
  simpa [wordProgram, ProgramLinking.relabelCfg, ProgramLinking.relocatePc,
    cfg, word] using h

def mask {m : ℕ} (s : Finset (Fin m)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ s))

@[simp] theorem mask_length {m : ℕ} (s : Finset (Fin m)) : (mask s).length = m := by
  simp [mask]

theorem mask_insert {m : ℕ} (s : Finset (Fin m)) (v : Fin m) :
    mask (insert v s) = (mask s).set v.val true := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have him : i < m := by simpa using hi
    by_cases he : i = v.val
    · subst i
      simp [mask, Fin.eta]
    · have hne : (⟨i, him⟩ : Fin m) ≠ v := by
        intro h; exact he (congrArg Fin.val h)
      simp [mask, Ne.symm he, hne]

/-- The measured routine implements actual finite-set insertion. The index
is runtime data, and both the program and its compiler multiplier are fixed. -/
theorem insert_mask_run {m : ℕ} (s : Finset (Fin m)) (v : Fin m)
    (index : List Bool) (hindex : index.length = v.val) (r : Regs) :
    ∃ rf, RunsIn wordProgram (8 * (m + 1))
      ⟨some wordProgram.entry, r, stackWords (mask s) index []⟩
      ⟨none, rf, stackWords (mask (insert v s)) [] []⟩ := by
  have hv : v.val < (mask s).length := by simpa using v.isLt
  have hsplit : (mask s).take v.val ++ (mask s)[v.val] :: (mask s).drop (v.val + 1) =
      mask s := by rw [← List.drop_eq_getElem_cons hv, List.take_append_drop]
  have hilen : index.length = ((mask s).take v.val).length := by
    simp [List.length_take, hindex]
  obtain ⟨rf, hr⟩ := word_run r ((mask s).take v.val) index (mask s)[v.val]
    ((mask s).drop (v.val + 1)) hilen
  refine ⟨rf, ?_⟩
  rw [hsplit, mask_length] at hr
  have hout : (mask s).take v.val ++ true :: (mask s).drop (v.val + 1) =
      mask (insert v s) := by
    rw [mask_insert, List.set_eq_take_append_cons_drop]
    simp [hv]
  simpa only [hout] using hr

theorem insert_mask_primitive {m : ℕ} (s : Finset (Fin m)) (v : Fin m)
    (index : List Bool) (hindex : index.length = v.val) (r : Regs) :
    ∃ rf, Computation.RunsIn (primitive wordProgram).step
      (primitiveOverhead wordProgram * (8 * (m + 1)))
      (primitiveCfg wordProgram
        ⟨some wordProgram.entry, r, stackWords (mask s) index []⟩)
      (primitiveCfg wordProgram
        ⟨none, rf, stackWords (mask (insert v s)) [] []⟩) := by
  obtain ⟨rf, hr⟩ := insert_mask_run s v index hindex r
  exact ⟨rf, primitive_execution wordProgram hr⟩

end Sudoku.GreedyActiveProgram
