import Sudoku.SudokuInputPipelineCorrectness
import Sudoku.SudokuWeightedAttachCall

/-! Native board preprocessing followed by paid canonical binary-weight
attachment. Public outputs are the unary/binary universe sizes, compatibility
word, static mask records, and weighted DP records. All other stacks are
cleared by actual instructions. -/

namespace Sudoku.SudokuWeightedInputProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open InputIndices
open SubexpIndexWidthProgram (unary)

abbrev atom (a : StructuredProgram.Atom 8 41) : Code := .base (.atom a)
def frontendPorts (i : Fin 40) : Fin 41 := Fin.castLE (by decide) i
private theorem frontendPorts_injective : Function.Injective frontendPorts := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 41 => i.val) h)

abbrev frontend : Code := .call (ProgramLinking.liftProgram
  SudokuInputPipelineProgram.program id frontendPorts)
abbrev copyMasks : Code := .call (StackRoutines.copyProgram 39 30 2 0 1)
abbrev seed : Code := .seq (atom (.set 0 false)) (atom (.push 1 0))
abbrev clear (port : Fin 41) : Code := .call (StackRoutines.clearProgram port 0 1)
def command : Code := .seq frontend (.seq copyMasks (.seq seed
  (.seq reverseCommand (.seq attachCommand (.seq (clear 0) (clear 15))))))
def program := compiled command 0 40

def seeded (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks 1 (false :: d.stacks 1)⟩

theorem seed_eval (d : Data) : Eval seed 2 d (seeded d) := by
  have h := (Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 8) false) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (.push (1 : Fin 41) 0) _))
  simpa [seed, atom, seeded, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    execInstr, StructuredProgram.State.ofCfg, StructuredProgram.State.withPC] using h

def cleared (port : Fin 41) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks port []⟩

theorem clear_eval (port : Fin 41) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) :=
  .call _ (ListRegisterProgram.clear_run port 0 1 d.regs d.stacks)

def weightedWire (b : ℕ) : List Bool :=
  Subexp.SelectorProgram.rawRecords
    (CanonicalAttachOrder.pairs (allRecords b).reverse 0)

/-- Each paired edge is assigned the exact canonical binary weight for its
stable arithmetic candidate rank. -/
theorem weightedWire_canonical (b : ℕ) :
    weightedWire b = Subexp.SelectorProgram.rawRecords
      (List.ofFn (fun i : Fin (b ^ 6) =>
        (mask ((candidateEquiv b).symm i), CanonicalWeightBits.word i))) := by
  have hrecords : allRecords b = List.ofFn (fun i : Fin (b ^ 6) =>
      mask ((candidateEquiv b).symm i)) := by
    simp [allRecords, allCandidates, List.ofFn_eq_map, List.map_map, Function.comp_def]
  rw [weightedWire, hrecords, CanonicalAttachOrder.pairs_canonical]

/-- Exact serialized size of the paired edge/weight table. -/
theorem weightedWire_length (b : ℕ) :
    (weightedWire b).length = (8 * b ^ 4 + 2 * b ^ 6 + 4) * b ^ 6 := by
  rw [weightedWire_canonical]
  simp [Subexp.SelectorProgram.rawRecords, List.length_flatMap,
    List.map_ofFn, Function.comp_def, Encoding.length_frame, CanonicalWeightBits.word_length] <;> ring

def maskWireBound (b : ℕ) : ℕ := 1 + (8 * b ^ 4 + 2) * b ^ 6
def boardWireBound (b : ℕ) : ℕ := b + 2 + (2 * b ^ 2 + 4) * b ^ 4

def sourceBudget (b : ℕ) : ℕ :=
  SudokuInputPipelineProgram.sourceBudget b + 17 * maskWireBound b +
    128 * (maskWireBound b + 1) ^ 2 + 2 * b + 2 * boardWireBound b + 14

/-- Every nonpublic stack is empty after native cleanup. -/
def Clean (d : Data) : Prop :=
  ∀ j : Fin 41, j = 17 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ d.stacks j = []

private theorem frontend_initial (input : List Bool) :
    embedState id frontendPorts (StructuredProgram.ioState 0 input : Data)
      (StructuredProgram.ioState 0 input : SudokuInputPipelineProgram.Data) =
      (StructuredProgram.ioState 0 input : Data) := by
  apply embedState_eq id frontendPorts Function.injective_id frontendPorts_injective
  · intro i; rfl
  · intro i
    change (if frontendPorts i = 0 then input else []) = (if i = 0 then input else [])
    have hi : frontendPorts i = 0 ↔ i = 0 := by
      constructor
      · intro h
        apply frontendPorts_injective
        exact h
      · rintro rfl
        rfl
    simp only [hi]
  · intro i hi
    exact False.elim (hi ⟨i, rfl⟩)
  · intro j _; rfl

/-- The wrapper consumes only the serialized Sudoku board. Weights, counters,
record reversal and cleanup are all executed by fixed native subprograms. -/
theorem program_run {b : ℕ} (board : Board b) :
    ∃ (nBinary : List Bool) (out : Data), RunsIn program (sourceBudget b)
      ((StructuredProgram.ioState 0 (boardWire board) : Data).withPC (some program.entry))
      (out.withPC none) ∧
      out.stacks 17 = unary (4 * b ^ 4) ∧ out.stacks 37 = nBinary ∧
      BinaryArithmetic.toNat nBinary = 4 * b ^ 4 ∧ nBinary.length ≤ 4 * b ^ 4 + 1 ∧
      out.stacks 38 = compatibilityMask board ∧ out.stacks 39 = staticWire b ∧
      out.stacks 40 = weightedWire b ∧ Clean out := by
  obtain ⟨nb, small, hfront, h39, h38, h17, h37, hv, hnbLen, h15, h1, hready⟩ :=
    SudokuInputPipelineProgram.program_run board
  obtain ⟨tf, htf, htrace⟩ := hfront
  let input : Data := StructuredProgram.ioState 0 (boardWire board)
  let a := embedState id frontendPorts input small
  have hfrontEval := eval_call_lifted SudokuInputPipelineProgram.program id frontendPorts
    input Function.injective_id frontendPorts_injective
    (a := (StructuredProgram.ioState 0 (boardWire board) : SudokuInputPipelineProgram.Data))
    (b := small) htrace
  rw [frontend_initial] at hfrontEval
  have ha (i : Fin 40) : a.stacks (frontendPorts i) = small.stacks i :=
    embedState_stack id frontendPorts input small frontendPorts_injective i
  have ha40 : a.stacks 40 = [] := by
    rw [embedState_stack_frame id frontendPorts input small 40]
    · simp [input, StructuredProgram.ioState]
    · rintro ⟨i, hi⟩
      have hh := congrArg Fin.val hi
      have := i.isLt
      simp only [frontendPorts, Fin.val_castLE, Fin.val_ofNat] at hh
      omega
  have hastore : ∀ j : Fin 41, j = 0 ∨ j = 1 ∨ j = 15 ∨ j = 17 ∨ j = 37 ∨
      j = 38 ∨ j = 39 ∨ a.stacks j = [] := by
    intro j
    by_cases hj : j.val < 40
    · let i : Fin 40 := ⟨j.val, hj⟩
      have he : frontendPorts i = j := Fin.ext rfl
      rw [← he, ha i]
      rcases hready.2.2.2.2.2.2 i with h | h | h | h | h | h | h | h
      · exact Or.inl (congrArg frontendPorts h)
      · exact Or.inr (Or.inl (congrArg frontendPorts h))
      · exact Or.inr (Or.inr (Or.inl (congrArg frontendPorts h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg frontendPorts h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg frontendPorts h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg frontendPorts h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg frontendPorts h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · have he : j = 40 := by apply Fin.ext; have := j.isLt; omega
      subst j
      simp [ha40]
  have ha0 : a.stacks 0 = unary b := (ha 0).trans hready.1
  have ha1 : a.stacks 1 = [] := (ha 1).trans h1
  have ha2 : a.stacks 2 = [] := by simpa using hastore 2
  have ha15 : a.stacks 15 = boardWire board := (ha 15).trans h15
  have ha30 : a.stacks 30 = [] := by simpa using hastore 30
  have ha32 : a.stacks 32 = [] := by simpa using hastore 32
  have ha39 : a.stacks 39 = staticWire b := (ha 39).trans h39
  have ha17 : a.stacks 17 = unary (4 * b ^ 4) := (ha 17).trans h17
  have ha37 : a.stacks 37 = nb := (ha 37).trans h37
  have ha38 : a.stacks 38 = compatibilityMask board := (ha 38).trans h38
  let f := afterCopy a 39 30 0 1
  have hcopy := copy_eval a 39 30 2 0 1 (by decide) (by decide) (by decide) (by decide) ha2
  have hf : f.stacks = Function.update a.stacks 30 (staticWire b) := by
    funext j
    simp [f, afterCopy, StackRoutines.copyStacks, ha30, ha39]
  let g := seeded f
  have hseed := seed_eval f
  obtain ⟨tr, h, hrev, hsh, htr⟩ := reverse_eval (allRecords b) g
    (by simp [g, seeded, hf, staticWire])
    (by simp [g, seeded, hf, ha1]) (by simp [g, seeded, hf, ha32])
  have haaux : ∀ i : Fin 10, i ≠ 0 → a.stacks (weightPorts i) = [] := by
    intro i hi
    have h := hastore (weightPorts i)
    fin_cases i <;> simp_all [weightPorts]
  have hhaux : ∀ i : Fin 10, i ≠ 0 → h.stacks (weightPorts i) = [] := by
    intro i hi
    have hi' := haaux i hi
    fin_cases i <;> first
      | contradiction
      | simpa [weightPorts, hsh, g, seeded, hf] using hi'
  obtain ⟨tw, w, hw, hsw, htw⟩ := attach_eval (allRecords b).reverse h
    (by simp [hsh]) hhaux
  have hsw' : w.stacks = Function.update a.stacks 40 (weightedWire b) := by
    funext j
    rw [hsw, hsh]
    by_cases hj40 : j = 40
    · subst j; simp [weightedWire]
    · by_cases hj1 : j = 1
      · subst j; simp [ha1]
      · by_cases hj30 : j = 30
        · subst j; simp [ha30]
        · simp [g, seeded, hf, hj40, hj1, hj30]
  let x := cleared 0 w
  let out := cleared 15 x
  have hx := clear_eval 0 w
  have ho := clear_eval 15 x
  have hout : out.stacks = Function.update
      (Function.update (Function.update a.stacks 40 (weightedWire b)) 0 []) 15 [] := by
    simp [out, x, cleared, hsw']
  have hclean : Clean out := by
    intro j
    by_cases h17 : j = 17
    · exact Or.inl h17
    by_cases h37 : j = 37
    · exact Or.inr (Or.inl h37)
    by_cases h38 : j = 38
    · exact Or.inr (Or.inr (Or.inl h38))
    by_cases h39 : j = 39
    · exact Or.inr (Or.inr (Or.inr (Or.inl h39)))
    by_cases h40 : j = 40
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h40))))
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    rcases hastore j with h0 | h1' | h15' | h17' | h37' | h38' | h39' | hempty
    · subst j; simp [hout]
    · subst j; simp [hout, ha1]
    · subst j; simp [hout]
    · exact False.elim (h17 h17')
    · exact False.elim (h37 h37')
    · exact False.elim (h38 h38')
    · exact False.elim (h39 h39')
    · by_cases hj0 : j = 0
      · subst j; simp [hout]
      · by_cases hj15 : j = 15
        · subst j; simp [hout]
        · simp [hout, h40, hj0, hj15, hempty]
  have hall := hfrontEval.seq (hcopy.seq (hseed.seq (hrev.seq (hw.seq (hx.seq ho)))))
  have hrun := compiled_halt_trace hall 0 40
  change Trace program _ _ _ at hrun
  refine ⟨nb, out, ⟨_, ?_, hrun⟩, ?_, ?_, hv, hnbLen, ?_, ?_, ?_, hclean⟩
  · have hwire := staticWire_length_le b
    have hboard := boardWire_length_le board
    have hrCost : tr ≤ 10 * maskWireBound b := by
      change tr ≤ 10 * (staticWire b).length at htr
      exact htr.trans (Nat.mul_le_mul_left 10 hwire)
    have hattach := CanonicalWeightAttachProgram.budget_le_wire (allRecords b).reverse
    have hreverse := SudokuInputPipelineProgram.records_reverse_length (allRecords b)
    change (ProgramEncoding.encodeRecords ((allRecords b).reverse)).length = _ at hreverse
    rw [hreverse] at hattach
    have hmon : ((staticWire b).length + 1) ^ 2 ≤ (maskWireBound b + 1) ^ 2 := by
      exact Nat.pow_le_pow_left (Nat.add_le_add_right hwire 1) 2
    have hwCost : tw ≤ 128 * (maskWireBound b + 1) ^ 2 :=
      htw.trans (hattach.trans (Nat.mul_le_mul_left 128 hmon))
    have hcLen : (a.stacks 39).length = (staticWire b).length := by rw [ha39]
    have hwLen : (w.stacks 0).length = b := by simp [hsw', ha0, unary]
    have hxLen : (x.stacks 15).length = (boardWire board).length := by
      simp [x, cleared, hsw', ha15]
    unfold sourceBudget maskWireBound boardWireBound at *
    rw [hcLen, hwLen, hxLen]
    omega
  · simpa [hout] using ha17
  · simpa [hout] using ha37
  · simpa [hout] using ha38
  · simpa [hout] using ha39
  · simp [hout]

theorem sourceBudget_le (b : ℕ) : sourceBudget b ≤ 1000000 * (b + 1) ^ 20 := by
  have h := SudokuInputPipelineProgram.sourceBudget_le b
  have hp : 100000 * (b + 1) ^ 14 + 17 * maskWireBound b +
      128 * (maskWireBound b + 1) ^ 2 + 2 * b + 2 * boardWireBound b + 14 ≤
      1000000 * (b + 1) ^ 20 := by
    unfold maskWireBound boardWireBound
    ring_nf
    omega
  unfold sourceBudget
  omega

/-- Uniform polynomial bound in the actual cell count. -/
theorem sourceBudget_cells (b : ℕ) : sourceBudget b ≤ 1000000 * (b ^ 4 + 1) ^ 20 := by
  apply (sourceBudget_le b).trans
  gcongr
  exact Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) b

/-- One fixed primitive implementation executes the entire weighted frontend. -/
theorem program_primitive {b : ℕ} (board : Board b) :
    ∃ (nBinary : List Bool) (out : Data), Computation.RunsIn (primitive program).step
      (primitiveOverhead program * sourceBudget b)
      (primitiveCfg program
        ((StructuredProgram.ioState 0 (boardWire board) : Data).withPC (some program.entry)))
      (primitiveCfg program (out.withPC none)) ∧
      out.stacks 17 = unary (4 * b ^ 4) ∧ out.stacks 37 = nBinary ∧
      BinaryArithmetic.toNat nBinary = 4 * b ^ 4 ∧ nBinary.length ≤ 4 * b ^ 4 + 1 ∧
      out.stacks 38 = compatibilityMask board ∧ out.stacks 39 = staticWire b ∧
      out.stacks 40 = weightedWire b ∧ Clean out := by
  obtain ⟨nb, out, hrun, h17, h37, hv, hlen, h38, h39, h40, hc⟩ := program_run board
  exact ⟨nb, out, BitProgram.primitive_execution program hrun,
    h17, h37, hv, hlen, h38, h39, h40, hc⟩

end Sudoku.SudokuWeightedInputProgram
