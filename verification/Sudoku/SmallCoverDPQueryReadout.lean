import Sudoku.SmallCoverDPEdgeFilter
import Sudoku.SmallCoverDPCellProgram

/-!
# Executing a weighted-cover optimum and feasibility readout

The finished associative table is read by the concrete preserving selector.
The optimum remains a binary word on stack 0. A separate fixed routine copies
the optimum and budget, compares their numerical values, and writes a single
answer bit on stack 1. Original table, target, budget and all other framed
input stacks survive, so an outer deletion controller can issue another query.
-/

namespace Sudoku.SmallCoverDPQueryReadout

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 20 35
abbrev Code := Cmd 20 35
abbrev copy := SmallCoverDPEdgeFilter.copy
abbrev copied := SmallCoverDPEdgeFilter.copied
abbrev atom := SmallCoverDPEdgeFilter.atom
abbrev KeepsLoop := SmallCoverDPEdgeFilter.KeepsLoop

def rowRegs : Fin 16 → Fin 20 := Fin.castAdd 4
def rowStacks : Fin 25 → Fin 35 := Fin.castAdd 10

theorem rowRegs_injective : Function.Injective rowRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 20 => x.val) h

theorem rowStacks_injective : Function.Injective rowStacks := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 35 => x.val) h

def readProgram := compiled (SmallCoverDPCellProgram.readValue 10 0) (14 : Fin 25) 0
abbrev read : Code := .call (ProgramLinking.liftProgram readProgram rowRegs rowStacks)

theorem read_eval (d : Data) (table : List (List Bool × List Bool)) (bits : List Bool)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (hfound : table.lookup (d.stacks 10) = some bits) (h0 : d.stacks 0 = [])
    (hempty : ∀ i ∈ ([18, 19, 20, 21, 22, 23, 24] : List (Fin 35)), d.stacks i = []) :
    ∃ n ≤ 9 * (Subexp.SelectorProgram.rawRecords table).length +
      Subexp.SelectorProgram.scanBudget (d.stacks 10) table +
      12 * (d.stacks 10).length + 9 * bits.length + 32, ∃ e : Data,
      Eval read n d e ∧ e.stacks = Function.update d.stacks 0 bits ∧ KeepsLoop d e := by
  let a : State 16 25 := ⟨d.regs ∘ rowRegs, d.stacks ∘ rowStacks⟩
  obtain ⟨n, hn, b, he, hs, hr⟩ := SmallCoverDPCellProgram.readValue_eval 10 0
    (Or.inl rfl) (Or.inl rfl) a table bits h14 hfound h0 (by
      intro i hi
      have hi' : rowStacks i ∈ ([18, 19, 20, 21, 22, 23, 24] : List (Fin 35)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rowStacks]
      exact hempty (rowStacks i) hi')
  have htr := compiled_halt_trace he (14 : Fin 25) 0
  have hlift := eval_call_lifted readProgram rowRegs rowStacks d
    rowRegs_injective rowStacks_injective htr
  have ha : embedState rowRegs rowStacks d a = d := by
    apply ExecClauseLookupProgram.embed_eq _ _ rowRegs_injective rowStacks_injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; rfl
    · intro i hi; rfl
  rw [ha] at hlift
  have hn' : n ≤ 9 * (Subexp.SelectorProgram.rawRecords table).length +
      Subexp.SelectorProgram.scanBudget (d.stacks 10) table +
      12 * (d.stacks 10).length + 9 * bits.length + 31 := by
    simpa [a, rowStacks] using hn
  refine ⟨n + 1, by omega,
    embedState rowRegs rowStacks d b, hlift, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, rowStacks j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ rowStacks_injective, hs]
      fin_cases j <;> simp [a, rowStacks]
    · rw [embedState_stack_frame _ _ _ _ i hi]
      have hne : i ≠ 0 := by intro h; exact hi ⟨0, h.symm⟩
      simp [hne]
  · apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hval := congrArg (fun x : Fin 20 => x.val) hj
    have hjlt := j.isLt
    simp [rowRegs] at hval
    omega

abbrev clearQuery : Code := .call (StackRoutines.clearProgram 10 0 1)

def queryCleared (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks 10 d.stacks⟩

theorem clearQuery_eval (d : Data) :
    Eval clearQuery (2 * (d.stacks 10).length + 3) d (queryCleared d) := by
  exact Eval.call _ (ListRegisterProgram.clear_run (10 : Fin 35) (0 : Fin 20) 1
    d.regs d.stacks)

abbrev commandOptimum : Code := .seq (copy 26 10) (.seq read clearQuery)
def optimumProgram := compiled commandOptimum (14 : Fin 35) 0

def optimumCost (table : List (List Bool × List Bool)) (query bits : List Bool) : ℕ :=
  9 * (Subexp.SelectorProgram.rawRecords table).length +
    Subexp.SelectorProgram.scanBudget query table + 21 * query.length + 9 * bits.length + 40

theorem optimumCost_le (table : List (List Bool × List Bool)) (query bits : List Bool) :
    optimumCost table query bits ≤
      100 * ((Subexp.SelectorProgram.rawRecords table).length + 1) *
        (query.length + bits.length + 1) := by
  have hs := AssociativeScanBound.scanBudget_le_input query table
  unfold optimumCost
  nlinarith [Nat.zero_le ((Subexp.SelectorProgram.rawRecords table).length * bits.length)]

theorem decisionCost_le (table : List (List Bool × List Bool))
    (query bits budget : List Bool) :
    optimumCost table query bits + 20 * (bits.length + budget.length + 1) ≤
      120 * ((Subexp.SelectorProgram.rawRecords table).length + 1) *
        (query.length + bits.length + budget.length + 1) := by
  have hs := optimumCost_le table query bits
  nlinarith [Nat.zero_le ((Subexp.SelectorProgram.rawRecords table).length * budget.length)]

/-- The source cost includes query copying, reversal inside the selector,
physical record lookup, payload parsing and query-workspace cleanup. -/
theorem commandOptimum_eval (d : Data) (table : List (List Bool × List Bool)) (bits : List Bool)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (hfound : table.lookup (d.stacks 26) = some bits) (h0 : d.stacks 0 = [])
    (h10 : d.stacks 10 = []) (h30 : d.stacks 30 = [])
    (hempty : ∀ i ∈ ([18, 19, 20, 21, 22, 23, 24] : List (Fin 35)), d.stacks i = []) :
    ∃ n ≤ optimumCost table (d.stacks 26) bits, ∃ e : Data,
      Eval commandOptimum n d e ∧ e.stacks = Function.update d.stacks 0 bits ∧ KeepsLoop d e := by
  let a := copied 26 10 d
  have ha := SmallCoverDPEdgeFilter.copy_eval 26 10 d
    (by decide) (by decide) (by decide) h30
  have ha10 : a.stacks 10 = d.stacks 26 := by
    simp [a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks, h10]
  obtain ⟨n, hn, b, hb, hbs, hbr⟩ := read_eval a table bits
    (by simpa [a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks] using h14)
    (by simpa only [ha10] using hfound)
    (by simpa [a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks] using h0)
    (by
      intro i hi
      have hi10 : i ≠ 10 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h | h | h | h | h <;> subst i <;> decide
      simpa [a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks, hi10] using hempty i hi)
  have hc := clearQuery_eval b
  have hb10 : b.stacks 10 = d.stacks 26 := by simp [hbs, ha10]
  refine ⟨(7 * (d.stacks 26).length + 5) + (n + (2 * (b.stacks 10).length + 3)),
    ?_, queryCleared b, ha.seq (hb.seq hc), ?_, ?_⟩
  · rw [ha10] at hn
    rw [hb10]
    unfold optimumCost
    omega
  · rw [show (queryCleared b).stacks = StackRoutines.clearStacks 10 b.stacks from rfl, hbs]
    funext i
    by_cases hi0 : i = 0 <;> by_cases hi10 : i = 10 <;>
      simp [StackRoutines.clearStacks, a, copied, SmallCoverDPEdgeFilter.copied,
        StackRoutines.copyStacks, hi0, hi10, h10]
  · have hclear : KeepsLoop b (queryCleared b) := by simp [KeepsLoop, SmallCoverDPEdgeFilter.KeepsLoop, queryCleared, readRegs]
    exact (SmallCoverDPEdgeFilter.copied_loop 26 10 d).trans (hbr.trans hclear)

def compareRegs : Fin 8 → Fin 20 := Fin.castAdd 12
def comparePorts : Fin 2 → Fin 35 := ![6, 7]
abbrev compare : Code := .call (ProgramLinking.liftProgram
  SubexpGuardProgram.Compare.program compareRegs comparePorts)

theorem compareRegs_injective : Function.Injective compareRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 20 => x.val) h

theorem comparePorts_injective : Function.Injective comparePorts := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [comparePorts]

theorem compare_eval (d : Data) :
    ∃ e : Data, Eval compare (10 * max (d.stacks 6).length (d.stacks 7).length + 6) d e ∧
      e.regs 0 = decide (BinaryArithmetic.toNat (d.stacks 6) < BinaryArithmetic.toNat (d.stacks 7)) ∧
      e.stacks = Function.update (Function.update d.stacks 6 []) 7 [] ∧ KeepsLoop d e := by
  obtain ⟨e, he, hf, hr, hs, hz⟩ := SubexpGuardProgram.compare_call
    compareRegs comparePorts compareRegs_injective comparePorts_injective d
  refine ⟨e, he, ?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    simpa [compareRegs, comparePorts] using hf
  · funext i
    by_cases hi6 : i = 6
    · subst i; simpa [comparePorts] using hz 0
    by_cases hi7 : i = 7
    · subst i; simpa [comparePorts] using hz 1
    have hfr := hs i (by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp [comparePorts] at hj <;> subst i <;> contradiction)
    simpa [hi6, hi7] using hfr
  · apply hr
    rintro ⟨j, hj⟩
    have hval := congrArg (fun x : Fin 20 => x.val) hj
    have hjlt := j.isLt
    simp [compareRegs] at hval
    omega

abbrev testBudget : Code := .seq (copy 32 6) (.seq (copy 0 7)
  (.seq compare (.seq (atom (.bnot 17 0)) (atom (.push 1 17)))))

def answer (optimum budget : List Bool) : Bool :=
  decide (BinaryArithmetic.toNat optimum ≤ BinaryArithmetic.toNat budget)

/-- Actual numerical comparison on copied binary operands, including the
single-bit output write. Trailing zero padding is allowed. -/
theorem testBudget_eval (d : Data) (h1 : d.stacks 1 = [])
    (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = []) (h30 : d.stacks 30 = []) :
    ∃ n ≤ 20 * ((d.stacks 0).length + (d.stacks 32).length + 1), ∃ e : Data,
      Eval testBudget n d e ∧
      e.stacks = Function.update d.stacks 1 [answer (d.stacks 0) (d.stacks 32)] ∧
      e.regs 17 = answer (d.stacks 0) (d.stacks 32) ∧ KeepsLoop d e := by
  let a := copied 32 6 d
  let b := copied 0 7 a
  have ha := SmallCoverDPEdgeFilter.copy_eval 32 6 d
    (by decide) (by decide) (by decide) h30
  have hb := SmallCoverDPEdgeFilter.copy_eval 0 7 a
    (by decide) (by decide) (by decide)
    (by simp [a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks, h30])
  have ha0 : a.stacks 0 = d.stacks 0 := by simp [a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks]
  have hb6 : b.stacks 6 = d.stacks 32 := by simp [b, a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks, h6]
  have hb7 : b.stacks 7 = d.stacks 0 := by simp [b, a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks, h7]
  obtain ⟨c, hc, hc0, hcs, hcl⟩ := compare_eval b
  have hcst : c.stacks = d.stacks := by
    rw [hcs]
    funext i
    by_cases hi6 : i = 6 <;> by_cases hi7 : i = 7 <;>
      simp [b, a, copied, SmallCoverDPEdgeFilter.copied, StackRoutines.copyStacks, hi6, hi7, h6, h7]
  let f := (StructuredProgram.Atom.bnot (17 : Fin 20) 0).eval c
  let e := (StructuredProgram.Atom.push (1 : Fin 35) (17 : Fin 20)).eval f
  have hf := SmallCoverDPEdgeFilter.atom_eval (StructuredProgram.Atom.bnot (17 : Fin 20) 0) c
  have he := SmallCoverDPEdgeFilter.atom_eval (StructuredProgram.Atom.push (1 : Fin 35) (17 : Fin 20)) f
  have hf17 : f.regs 17 = answer (d.stacks 0) (d.stacks 32) := by
    change (!c.regs 0) = answer (d.stacks 0) (d.stacks 32)
    rw [hc0, hb6, hb7]
    simp [answer, ← decide_not]
  refine ⟨(7 * (d.stacks 32).length + 5) + ((7 * (a.stacks 0).length + 5) +
    ((10 * max (b.stacks 6).length (b.stacks 7).length + 6) + (1 + 1))),
    ?_, e, ha.seq (hb.seq (hc.seq (hf.seq he))), ?_, ?_, ?_⟩
  · rw [ha0, hb6, hb7]
    have hm := max_le (Nat.le_add_left (d.stacks 32).length (d.stacks 0).length)
      (Nat.le_add_right (d.stacks 0).length (d.stacks 32).length)
    omega
  · change Function.update c.stacks 1 (f.regs 17 :: c.stacks 1) = _
    rw [hcst, hf17, h1]
  · exact hf17
  · have hlast : KeepsLoop c e := by
      simp [KeepsLoop, SmallCoverDPEdgeFilter.KeepsLoop, e, f,
        StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, execInstr]
    exact (SmallCoverDPEdgeFilter.copied_loop 32 6 d).trans
      ((SmallCoverDPEdgeFilter.copied_loop 0 7 a).trans (hcl.trans hlast))

abbrev commandDecision : Code := .seq commandOptimum testBudget
def decisionProgram := compiled commandDecision (14 : Fin 35) 1

theorem commandDecision_eval (d : Data) (table : List (List Bool × List Bool)) (bits : List Bool)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (hfound : table.lookup (d.stacks 26) = some bits)
    (hempty : ∀ i ∈ ([0, 1, 6, 7, 10, 18, 19, 20, 21, 22, 23, 24, 30] : List (Fin 35)),
      d.stacks i = []) :
    ∃ n ≤ optimumCost table (d.stacks 26) bits +
      20 * (bits.length + (d.stacks 32).length + 1), ∃ e : Data,
      Eval commandDecision n d e ∧
      e.stacks = Function.update (Function.update d.stacks 0 bits) 1
        [answer bits (d.stacks 32)] ∧
      e.regs 17 = answer bits (d.stacks 32) ∧ KeepsLoop d e := by
  obtain ⟨n, hn, a, ha, has, har⟩ := commandOptimum_eval d table bits h14 hfound
    (hempty 0 (by simp)) (hempty 10 (by simp)) (hempty 30 (by simp))
    (by
      intro i hi
      apply hempty i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  obtain ⟨m, hm, e, he, hes, her, hel⟩ := testBudget_eval a
    (by simpa [has] using hempty 1 (by simp))
    (by simpa [has] using hempty 6 (by simp))
    (by simpa [has] using hempty 7 (by simp))
    (by simpa [has] using hempty 30 (by simp))
  refine ⟨n + m, ?_, e, ha.seq he, ?_, ?_, har.trans hel⟩
  · simp only [has, Function.update_same, Function.update_noteq (by decide : (32 : Fin 35) ≠ 0)] at hm
    omega
  · simpa [has] using hes
  · simpa [has] using her

theorem decision_primitive (d : Data) (table : List (List Bool × List Bool)) (bits : List Bool)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (hfound : table.lookup (d.stacks 26) = some bits)
    (hempty : ∀ i ∈ ([0, 1, 6, 7, 10, 18, 19, 20, 21, 22, 23, 24, 30] : List (Fin 35)),
      d.stacks i = []) :
    ∃ e : Data, Computation.RunsIn (BitProgram.primitive decisionProgram).step
      (primitiveOverhead decisionProgram * (optimumCost table (d.stacks 26) bits +
        20 * (bits.length + (d.stacks 32).length + 1) + 1))
      (primitiveCfg decisionProgram (d.withPC (some decisionProgram.entry)))
      (primitiveCfg decisionProgram (e.withPC none)) ∧
      e.stacks = Function.update (Function.update d.stacks 0 bits) 1
        [answer bits (d.stacks 32)] := by
  obtain ⟨n, hn, e, he, hs, _, _⟩ := commandDecision_eval d table bits h14 hfound hempty
  refine ⟨e, BitProgram.primitive_execution decisionProgram ?_, hs⟩
  exact ⟨n + 1, by omega, compiled_halt_trace he (14 : Fin 35) 1⟩

end Sudoku.SmallCoverDPQueryReadout
