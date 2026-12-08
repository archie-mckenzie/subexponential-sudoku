import OAI.Algorithms.SubexponentialSAT.BinaryPrograms
import Mathlib.Data.List.OfFn

/-!
A fixed six-stack program emits the incidence mask of four prepared unary
positions. Each position is supplied as `false^offset ++ [true]`; the universe
width is a separate unary word. Preparing those counters from Sudoku
coordinates belongs to the outer input program, not to this measured scan.
-/

namespace Sudoku.FourScopeMaskProgram

open OAI.Algorithms.SubexponentialSAT
open Computation

abbrev Regs := Fin 6 → Bool
abbrev Config := BitProgram.Cfg 6 6 11

def pulse (i : ℕ) : List Bool := List.replicate i false ++ [true]

def merged : ℕ → List Bool → List Bool → List Bool → List Bool → List Bool
  | 0, _, _, _, _ => []
  | n + 1, a, b, c, d =>
      (((a.head?.getD false || b.head?.getD false) || c.head?.getD false) ||
        d.head?.getD false) :: merged n a.tail b.tail c.tail d.tail

@[simp] theorem merged_length (n : ℕ) (a b c d : List Bool) :
    (merged n a b c d).length = n := by
  induction n generalizing a b c d <;> simp [merged, *]

/-- Six Boolean registers, six stacks, eleven labels; all dimensions are
independent of the offsets and the universe width. -/
def program : BitProgram.Program 6 6 11 where
  inputStack := 0
  outputStack := 5
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 5 1
    | 1 => .branch 5 2 10
    | 2 => .pop 1 0 5 3
    | 3 => .pop 2 1 5 4
    | 4 => .pop 3 2 5 5
    | 5 => .pop 4 3 5 6
    | 6 => .bor 4 0 1 7
    | 7 => .bor 4 4 2 8
    | 8 => .bor 4 4 3 9
    | 9 => .push 5 4 0
    | _ => .halt

def stackState (width a b c d out : List Bool) : Fin 6 → List Bool :=
  fun i => if i = 0 then width else if i = 1 then a else if i = 2 then b
    else if i = 3 then c else if i = 4 then d else out

def cfg (pc : Option (Fin 11)) (r : Regs) (width a b c d out : List Bool) : Config :=
  ⟨pc, r, stackState width a b c d out⟩

@[simp] theorem stack_width (width a b c d out : List Bool) :
    stackState width a b c d out 0 = width := rfl
@[simp] theorem stack_a (width a b c d out : List Bool) :
    stackState width a b c d out 1 = a := rfl
@[simp] theorem stack_b (width a b c d out : List Bool) :
    stackState width a b c d out 2 = b := rfl
@[simp] theorem stack_c (width a b c d out : List Bool) :
    stackState width a b c d out 3 = c := rfl
@[simp] theorem stack_d (width a b c d out : List Bool) :
    stackState width a b c d out 4 = d := rfl
@[simp] theorem stack_out (width a b c d out : List Bool) :
    stackState width a b c d out 5 = out := rfl

@[simp] theorem update_width (width a b c d out next : List Bool) :
    Function.update (stackState width a b c d out) 0 next = stackState next a b c d out := by
  funext i; fin_cases i <;> simp [stackState]
@[simp] theorem update_a (width a b c d out next : List Bool) :
    Function.update (stackState width a b c d out) 1 next = stackState width next b c d out := by
  funext i; fin_cases i <;> simp [stackState]
@[simp] theorem update_b (width a b c d out next : List Bool) :
    Function.update (stackState width a b c d out) 2 next = stackState width a next c d out := by
  funext i; fin_cases i <;> simp [stackState]
@[simp] theorem update_c (width a b c d out next : List Bool) :
    Function.update (stackState width a b c d out) 3 next = stackState width a b next d out := by
  funext i; fin_cases i <;> simp [stackState]
@[simp] theorem update_d (width a b c d out next : List Bool) :
    Function.update (stackState width a b c d out) 4 next = stackState width a b c next out := by
  funext i; fin_cases i <;> simp [stackState]
@[simp] theorem update_out (width a b c d out next : List Bool) :
    Function.update (stackState width a b c d out) 5 next = stackState width a b c d next := by
  funext i; fin_cases i <;> simp [stackState]

def roundRegs (r : Regs) (w : Bool) (a b c d : Option Bool) : Regs :=
  let r0 := BitProgram.readRegs r 0 5 (some w)
  let r1 := BitProgram.readRegs r0 0 5 a
  let r2 := BitProgram.readRegs r1 1 5 b
  let r3 := BitProgram.readRegs r2 2 5 c
  let r4 := BitProgram.readRegs r3 3 5 d
  let r5 := Function.update r4 4 (r4 0 || r4 1)
  let r6 := Function.update r5 4 (r5 4 || r5 2)
  Function.update r6 4 (r6 4 || r6 3)

theorem round (r : Regs) (w : Bool) (width a b c d out : List Bool) :
    BitProgram.Trace program 10 (cfg (some 0) r (w :: width) a b c d out)
      (cfg (some 0) (roundRegs r w a.head? b.head? c.head? d.head?)
        width a.tail b.tail c.tail d.tail
        ((((a.head?.getD false || b.head?.getD false) || c.head?.getD false) ||
          d.head?.getD false) :: out)) := by
  apply Trace.of_iterate
  simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
    program, cfg, roundRegs, BitProgram.readRegs]

theorem finish (r : Regs) (a b c d out : List Bool) :
    BitProgram.Trace program 3 (cfg (some 0) r [] a b c d out)
      (cfg none (BitProgram.readRegs r 0 5 none) [] a b c d out) := by
  apply Trace.of_iterate
  simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
    program, cfg, BitProgram.readRegs]

/-- Every emitted bit uses ten source instructions, including four input
pops and three Boolean OR gates. The final empty-width test costs three. -/
theorem run (r : Regs) (width a b c d out : List Bool) :
    ∃ rf : Regs, BitProgram.Trace program (10 * width.length + 3)
      (cfg (some 0) r width a b c d out)
      (cfg none rf [] (a.drop width.length) (b.drop width.length)
        (c.drop width.length) (d.drop width.length)
        ((merged width.length a b c d).reverse ++ out)) := by
  induction width generalizing r a b c d out with
  | nil =>
    exact ⟨BitProgram.readRegs r 0 5 none, by simpa [merged] using finish r a b c d out⟩
  | cons w width ih =>
    obtain ⟨rf, hr⟩ := ih (roundRegs r w a.head? b.head? c.head? d.head?)
      a.tail b.tail c.tail d.tail
      ((((a.head?.getD false || b.head?.getD false) || c.head?.getD false) ||
        d.head?.getD false) :: out)
    refine ⟨rf, ?_⟩
    have ht := (round r w width a b c d out).trans hr
    convert ht using 1 <;>
      simp [merged, List.reverse_cons, List.append_assoc, List.drop_tail] <;> omega

theorem merged_getElem (n : ℕ) (a b c d : List Bool) (i : ℕ) (hi : i < n) :
    (merged n a b c d)[i]'(by simp [hi]) =
      (((((a.drop i).head?.getD false) || ((b.drop i).head?.getD false)) ||
        ((c.drop i).head?.getD false)) || ((d.drop i).head?.getD false)) := by
  induction n generalizing a b c d i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [merged]
    | succ i =>
      have hii : i < n := by omega
      simpa [merged, List.drop_tail] using ih a.tail b.tail c.tail d.tail i hii

@[simp] theorem pulse_head_drop (a i : ℕ) :
    ((pulse a).drop i).head?.getD false = decide (i = a) := by
  induction a generalizing i with
  | zero => cases i <;> simp [pulse]
  | succ a ih =>
    cases i with
    | zero => simp [pulse, List.replicate_succ]
    | succ i => simpa [pulse, List.replicate_succ] using ih i

/-- The emitted mask has exactly the requested positions set. Coincident
positions are harmless; the scan emits their Boolean union. -/
theorem merged_pulse (n a b c d : ℕ) :
    merged n (pulse a) (pulse b) (pulse c) (pulse d) =
      List.ofFn (fun i : Fin n => decide (i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = d)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [merged_getElem n _ _ _ _ i (by simpa using hi)]
    simp only [pulse_head_drop, List.getElem_ofFn, Bool.decide_or, Bool.or_assoc]

/-- Prepared offsets execute on the primitive Boolean tape machine. This
includes all source operations; the compiler coefficient is fixed once. -/
theorem primitive_run (r : Regs) (width a b c d out : List Bool) :
    ∃ rf : Regs, RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (10 * width.length + 3))
      (BitProgram.primitiveCfg program (cfg (some 0) r width a b c d out))
      (BitProgram.primitiveCfg program
        (cfg none rf [] (a.drop width.length) (b.drop width.length)
          (c.drop width.length) (d.drop width.length)
          ((merged width.length a b c d).reverse ++ out))) := by
  obtain ⟨rf, hr⟩ := run r width a b c d out
  exact ⟨rf, BitProgram.primitive_trace program hr⟩


/-- A fixed transfer restores forward requirement order. -/
def wordProgram : BitProgram.Program 6 6 15 :=
  ProgramLinking.link program
    (StackRoutines.transferProgram (5 : Fin 6) 0 (0 : Fin 6) 5)

/-- Once all four pulses lie in the universe, the word program consumes
all prepared counters and returns only the ordinary forward incidence mask. -/
theorem word_run (r : Regs) (width a b c d : List Bool)
    (ha : a.length ≤ width.length) (hb : b.length ≤ width.length)
    (hc : c.length ≤ width.length) (hd : d.length ≤ width.length) :
    ∃ rf : Regs, BitProgram.RunsIn wordProgram (13 * width.length + 6)
      ⟨some 0, r, stackState width a b c d []⟩
      ⟨none, rf, stackState (merged width.length a b c d) [] [] [] [] []⟩ := by
  obtain ⟨rf, hr⟩ := run r width a b c d []
  let word := merged width.length a b c d
  let reverseProgram := StackRoutines.transferProgram (5 : Fin 6) 0 (0 : Fin 6) 5
  have hr' : BitProgram.RunsIn program (10 * width.length + 3)
      (cfg (some 0) r width a b c d [])
      (cfg none rf [] [] [] [] [] word.reverse) := by
    refine ⟨10 * width.length + 3, le_rfl, ?_⟩
    simpa [List.drop_eq_nil_of_le ha, List.drop_eq_nil_of_le hb,
      List.drop_eq_nil_of_le hc, List.drop_eq_nil_of_le hd, word] using hr
  have ht := StackRoutines.transferProgram_trace (5 : Fin 6) 0 (0 : Fin 6) 5
    (by decide) (by decide) rf (stackState [] [] [] [] [] word.reverse)
  have hh := StackRoutines.halt_after_trace reverseProgram ht 3 rfl rfl
  have hs : BitProgram.RunsIn reverseProgram (3 * width.length + 3)
      (ProgramLinking.enter reverseProgram (cfg none rf [] [] [] [] [] word.reverse))
      ⟨none, BitProgram.readRegs rf 0 5 none, stackState word [] [] [] [] []⟩ := by
    refine ⟨3 * word.reverse.length + 2 + 1, by simp [word] <;> omega, ?_⟩
    have hstack : StackRoutines.transferStacks (5 : Fin 6) 0
        (stackState [] [] [] [] [] word.reverse) = stackState word [] [] [] [] [] := by
      funext i
      fin_cases i <;>
        simp [StackRoutines.transferStacks, stackState, List.reverse_reverse]
    change BitProgram.Trace reverseProgram (3 * word.reverse.length + 2 + 1)
      ⟨some 0, rf, stackState [] [] [] [] [] word.reverse⟩
      ⟨none, BitProgram.readRegs rf 0 5 none, stackState word [] [] [] [] []⟩
    simpa only [StackRoutines.transferResult, hstack, stack_out] using hh
  have linked := ProgramLinking.link_runsIn program reverseProgram hr' rfl hs
  refine ⟨BitProgram.readRegs rf 0 5 none, ?_⟩
  convert linked using 1 <;>
    (try simp [wordProgram, reverseProgram, ProgramLinking.relabelCfg,
      ProgramLinking.relocatePc, StackRoutines.transferProgram, cfg, word]) <;> omega

/-- A source-program interface suitable for linking into the outer parser.
The four offsets and width are runtime data, and initial registers are arbitrary. -/
theorem offsets_run (r : Regs) (n a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    ∃ rf : Regs, BitProgram.RunsIn wordProgram (13 * n + 6)
      ⟨some 0, r,
        stackState (List.replicate n false) (pulse a) (pulse b) (pulse c) (pulse d) []⟩
      ⟨none, rf, stackState
        (List.ofFn (fun i : Fin n =>
          decide (i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = d))) [] [] [] [] []⟩ := by
  obtain ⟨rf, hr⟩ := word_run r (List.replicate n false)
    (pulse a) (pulse b) (pulse c) (pulse d)
    (by simpa [pulse] using ha) (by simpa [pulse] using hb)
    (by simpa [pulse] using hc) (by simpa [pulse] using hd)
  exact ⟨rf, by simpa only [List.length_replicate, merged_pulse] using hr⟩

/-- The concrete forward-mask emission bound, including output reversal,
for the four unary offsets supplied by Sudoku's coordinate preprocessing. -/
theorem offsets_primitive (n a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    ∃ rf : Regs, RunsIn (BitProgram.primitive wordProgram).step
      (BitProgram.primitiveOverhead wordProgram * (13 * n + 6))
      (BitProgram.primitiveCfg wordProgram
        ⟨some 0, fun _ => false,
          stackState (List.replicate n false) (pulse a) (pulse b) (pulse c) (pulse d) []⟩)
      (BitProgram.primitiveCfg wordProgram
        ⟨none, rf, stackState
          (List.ofFn (fun i : Fin n =>
            decide (i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = d))) [] [] [] [] []⟩) := by
  obtain ⟨rf, hr⟩ := offsets_run (fun _ => false) n a b c d ha hb hc hd
  exact ⟨rf, BitProgram.primitive_execution wordProgram hr⟩

end Sudoku.FourScopeMaskProgram
