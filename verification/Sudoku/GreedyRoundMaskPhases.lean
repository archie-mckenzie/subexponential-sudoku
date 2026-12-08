import Sudoku.GreedyRoundCalls
import Sudoku.GreedyRoundActivePhase

/-! Actual copy/call/cleanup composition for the active-mask consumers. -/

namespace Sudoku.GreedyRoundProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

attribute [local simp] Port.active Port.vertices Port.count Port.threshold Port.copyScratch

theorem copied_stackBits (a : Data) (src dst : Fin 64) :
    stackBits (afterCopy a src dst 0 1).stacks =
      stackBits a.stacks + (a.stacks src).length := by
  have h := stackBits_update a.stacks dst (a.stacks src ++ a.stacks dst)
  simp only [List.length_append] at h
  change stackBits (Function.update a.stacks dst (a.stacks src ++ a.stacks dst)) = _
  omega

private theorem indexInput_bits (bits : List Bool) :
    stackBits (indexInput bits).stacks = bits.length := by
  simp [stackBits, indexInput, GreedyIndexRecordsProgram.stackWords, Fin.sum_univ_succ]

private theorem countInput_bits (bits : List Bool) :
    stackBits (countInput bits).stacks = bits.length := by
  simp [stackBits, countInput, Fin.sum_univ_succ]

noncomputable def indicesResult {m : ℕ} (s : Finset (Fin m)) (a : Data) : Data :=
  GreedyRoundFrame.result (registers (by decide)) indicesStacks 0 1 workStacks workRegisters
    (afterCopy a Port.active Port.vertices 0 1) (indexOutput (GreedyActiveIndexSemantics.mask s))

/-- The phase copies the real mask, encodes its true positions, and physically
erases the encoder's position counter before returning. -/
theorem buildIndices_eval {m : ℕ} (s : Finset (Fin m)) (a : Data)
    (hmask : a.stacks Port.active = GreedyActiveIndexSemantics.mask s)
    (hout : a.stacks Port.vertices = []) (htmp : a.stacks Port.copyScratch = [])
    (hw : ∀ j : Fin 64, j.val < 16 → a.stacks j = [])
    (hr : ∀ j : Fin 20, j.val < 10 → a.regs j = false) :
    ∃ t ≤ 3400 * (stackBits a.stacks + (m + 1)^2 + 1),
      Eval buildIndices t a (indicesResult s a) ∧
      (indicesResult s a).stacks Port.vertices =
        GreedySelectVertexProgram.vertexWire (GreedyActiveIndexSemantics.candidates s) := by
  let bits := GreedyActiveIndexSemantics.mask s
  let b := afterCopy a Port.active Port.vertices 0 1
  have hc := copy_eval Port.active Port.vertices a (by decide) (by decide) (by decide) htmp
  have hb : embedState (registers (by decide)) indicesStacks b (indexInput bits) = b := by
    apply embedState_eq _ _ (registers_injective _) indicesStacks_injective
    · intro i
      fin_cases i <;> simp [b, afterCopy, registers, indexInput, readRegs,
        hr 2 (by decide), hr 3 (by decide)]
    · intro i
      fin_cases i <;> simp [b, afterCopy, indicesStacks, indexInput,
        GreedyIndexRecordsProgram.stackWords, StackRoutines.copyStacks, bits, hmask, hout,
        hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]
    · intro j hj; rfl
    · intro j hj; rfl
  obtain ⟨n, hn, ht⟩ := GreedyActiveIndexSemantics.program_candidates_runs s
  rw [indexInput_initial] at ht
  obtain ⟨u, hu, he⟩ := GreedyRoundFrame.invoke_eval_bounded
    GreedyIndexRecordsProgram.program (registers (by decide)) indicesStacks 0 1
    workStacks workRegisters b (registers_injective _) indicesStacks_injective
    (a := indexInput bits) (b := indexOutput bits) ht
  rw [hb] at he
  have hf := hc.seq he
  refine ⟨_, ?_, hf, ?_⟩
  · have hbsize : stackBits b.stacks = stackBits a.stacks + m := by
      dsimp only [b]
      rw [copied_stackBits, hmask, GreedyActiveIndexSemantics.mask_length]
    rw [hbsize, indexInput_bits] at hu
    have hlen : bits.length = m := GreedyActiveIndexSemantics.mask_length s
    rw [hlen] at hu
    simp only [GreedyRoundFrame.invokeBudget, workStacks, workRegisters,
      List.length_map, List.length_finRange] at hu
    simp only [hmask, GreedyActiveIndexSemantics.mask_length]
    have hm : m ≤ (m + 1)^2 := by nlinarith
    omega
  · have h := GreedyRoundFrame.result_output (registers (by decide)) indicesStacks 0 1
      workStacks workRegisters b (indexOutput bits) indicesStacks_injective 0 (by decide)
    simpa [indicesResult, bits, b, indexOutput, indicesStacks,
      GreedyIndexRecordsProgram.stackWords, GreedyActiveIndexSemantics.records_eq_candidates,
      GreedySelectVertexProgram.vertexWire, GreedySelectVertexProgram.vertexRecords,
      GreedyIndexRecordsProgram.unary, Subexp.UnaryCompare.encode] using h

noncomputable def countResult {m : ℕ} (s : Finset (Fin m)) (a : Data) : Data :=
  GreedyRoundFrame.result (registers (by decide)) countStacks 0 1 workStacks workRegisters
    (afterCopy a Port.active 0 0 1) (countOutput s.card)

/-- The counted word is made by scanning the actual active mask. The copy,
all popcount instructions, and workspace erasure are included. -/
theorem countActive_eval {m : ℕ} (s : Finset (Fin m)) (a : Data)
    (hmask : a.stacks Port.active = GreedyActiveIndexSemantics.mask s)
    (hout : a.stacks Port.count = []) (htmp : a.stacks Port.copyScratch = [])
    (hw : ∀ j : Fin 64, j.val < 16 → a.stacks j = [])
    (hr : ∀ j : Fin 20, j.val < 10 → a.regs j = false) :
    ∃ t ≤ 300 * (stackBits a.stacks + m + 1),
      Eval countActive t a (countResult s a) ∧
      (countResult s a).stacks Port.count = List.replicate s.card true := by
  let bits := GreedyActiveIndexSemantics.mask s
  let b := afterCopy a Port.active 0 0 1
  have hc := copy_eval Port.active 0 a (by decide) (by decide) (by decide) htmp
  have hb : embedState (registers (by decide)) countStacks b (countInput bits) = b := by
    apply embedState_eq _ _ (registers_injective _) countStacks_injective
    · intro i
      fin_cases i <;> simp [b, afterCopy, registers, countInput, readRegs]
    · intro i
      fin_cases i <;> simp [b, afterCopy, countStacks, countInput,
        StackRoutines.copyStacks, bits, hmask, hout, hw 0 (by decide)]
    · intro j hj; rfl
    · intro j hj; rfl
  have ht := GreedyDegreeProgram.halt_trace bits
  rw [GreedyDegreeProgram.initial_eq] at ht
  simp only [bits, GreedyDegreeProgram.final, GreedyActiveIndexSemantics.mask_length,
    GreedyActiveIndexSemantics.mask_count_true] at ht
  obtain ⟨u, hu, he⟩ := GreedyRoundFrame.invoke_eval_bounded GreedyDegreeProgram.program
    (registers (by decide)) countStacks 0 1 workStacks workRegisters b
    (registers_injective _) countStacks_injective
    (a := countInput bits) (b := countOutput s.card) ht
  rw [hb] at he
  have hf := hc.seq he
  refine ⟨_, ?_, hf, ?_⟩
  · have hbsize : stackBits b.stacks = stackBits a.stacks + m := by
      dsimp only [b]
      rw [copied_stackBits, hmask, GreedyActiveIndexSemantics.mask_length]
    rw [hbsize, countInput_bits] at hu
    have hlen : bits.length = m := GreedyActiveIndexSemantics.mask_length s
    rw [hlen] at hu
    simp only [GreedyRoundFrame.invokeBudget, workStacks, workRegisters,
      List.length_map, List.length_finRange] at hu
    have hc : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
    simp only [hmask, GreedyActiveIndexSemantics.mask_length]
    omega
  · exact GreedyRoundFrame.result_output (registers (by decide)) countStacks 0 1
      workStacks workRegisters b (countOutput s.card) countStacks_injective 1 (by decide)

/-- The threshold word is copied physically before destructive comparison.
The continuation bit is kept live for the immediately following branch. -/
theorem testThreshold_eval (card ell d : ℕ) (a : Data)
    (hc : a.stacks Port.count = List.replicate card true)
    (ht : a.stacks Port.threshold = Subexp.UnaryCompare.encode (ell * d))
    (h0 : a.stacks 0 = []) (htmp : a.stacks Port.copyScratch = []) :
    ∃ t b, t ≤ 7 * (ell * d) + 4 * card + 13 ∧
      Eval testThreshold t a b ∧ b.regs 3 = decide (ell * d < card) ∧
      (∀ j : Fin 64, 16 ≤ j.val → j ≠ Port.count → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  let a₁ := afterCopy a Port.threshold 0 0 1
  let localRegs : Fin 4 → Bool := fun i => a₁.regs (registers (by decide) i)
  have hcopy := copy_eval Port.threshold 0 a (by decide) (by decide) (by decide) htmp
  have hinput : embedState (registers (by decide)) thresholdStacks a₁
      (GreedyControllerProgram.Threshold.input localRegs
        (List.replicate card true) (Subexp.UnaryCompare.encode (ell * d))) = a₁ := by
    apply embedState_eq _ _ (registers_injective _) thresholdStacks_injective
    · intro i; rfl
    · intro i
      fin_cases i <;> simp [a₁, afterCopy, thresholdStacks,
        GreedyControllerProgram.Threshold.input, Subexp.UnaryCompare.pairStacks,
        StackRoutines.copyStacks, hc, ht, h0]
    · intro j hj; rfl
    · intro j hj; rfl
  obtain ⟨n, hn, e, he, hout⟩ := thresholdCall_eval (List.replicate card true)
    (Subexp.UnaryCompare.encode (ell * d)) localRegs a₁
  rw [hinput] at he
  let b := embedState (registers (by decide)) thresholdStacks a₁ e
  refine ⟨_, b, ?_, hcopy.seq he, ?_, ?_, ?_⟩
  · simp only [List.length_replicate, Subexp.UnaryCompare.encode_length] at hn
    simp only [ht, Subexp.UnaryCompare.encode_length]
    have hm := Nat.min_le_left card (ell * d)
    omega
  · simpa only [List.length_replicate, Subexp.UnaryCompare.encode_length] using hout
  · intro j hj hjc
    have hnot : ¬∃ i, thresholdStacks i = j := by
      rintro ⟨i, hi⟩
      have hp : ∀ i, thresholdStacks i = Port.count ∨ (thresholdStacks i).val < 16 := by decide
      rcases hp i with hiCount | hiLow
      · exact hjc (hi.symm.trans hiCount)
      · have hv := congrArg (fun p : Fin 64 => p.val) hi
        omega
    have h := embedState_stack_frame (registers (by decide)) thresholdStacks a₁ e j hnot
    have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
    simpa [b, a₁, afterCopy, StackRoutines.copyStacks, hj0] using h
  · intro j hj
    have hnot : ¬∃ i, registers (by decide : 4 ≤ 20) i = j := by
      rintro ⟨i, hi⟩
      have hh := congrArg Fin.val hi
      have hb := i.isLt
      change i.val = j.val at hh
      omega
    have h := embedState_register_frame (registers (by decide)) thresholdStacks a₁ e j hnot
    have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
    have hj1 : j ≠ 1 := by intro hh; subst j; simp at hj
    simpa [b, a₁, afterCopy, readRegs, hj0, hj1] using h

theorem mem_workStacks (j : Fin 64) : j ∈ workStacks ↔ j.val < 16 := by
  constructor
  · intro hj
    obtain ⟨i, _, he⟩ := List.mem_map.mp hj
    have hval := congrArg Fin.val he
    change i.val = j.val at hval
    have hi := i.isLt
    omega
  · intro hj
    apply List.mem_map.mpr
    exact ⟨⟨j.val, hj⟩, List.mem_finRange _, by apply Fin.ext; rfl⟩

theorem mem_workRegisters (j : Fin 20) : j ∈ workRegisters ↔ j.val < 10 := by
  constructor
  · intro hj
    obtain ⟨i, _, he⟩ := List.mem_map.mp hj
    have hval := congrArg Fin.val he
    change i.val = j.val at hval
    have hi := i.isLt
    omega
  · intro hj
    apply List.mem_map.mpr
    exact ⟨⟨j.val, hj⟩, List.mem_finRange _, by apply Fin.ext; rfl⟩

theorem indicesResult_high {m : ℕ} (s : Finset (Fin m)) (a : Data)
    (j : Fin 64) (hj : 16 ≤ j.val) (hjo : j ≠ Port.vertices) :
    (indicesResult s a).stacks j = a.stacks j := by
  have hnot : ¬∃ i, indicesStacks i = j := by
    rintro ⟨i, hi⟩
    have hp : ∀ i, indicesStacks i = Port.vertices ∨ (indicesStacks i).val < 16 := by decide
    rcases hp i with hiVertex | hiLow
    · exact hjo (hi.symm.trans hiVertex)
    · have hv := congrArg (fun p : Fin 64 => p.val) hi
      omega
  have h := GreedyRoundFrame.result_frame (registers (by decide)) indicesStacks 0 1
    workStacks workRegisters (afterCopy a Port.active Port.vertices 0 1)
    (indexOutput (GreedyActiveIndexSemantics.mask s)) j hnot
    (GreedyRoundActivePhase.high_not_work j (by omega))
  simpa [indicesResult, afterCopy, StackRoutines.copyStacks, hjo] using h

theorem countResult_high {m : ℕ} (s : Finset (Fin m)) (a : Data)
    (j : Fin 64) (hj : 16 ≤ j.val) (hjo : j ≠ Port.count) :
    (countResult s a).stacks j = a.stacks j := by
  have hnot : ¬∃ i, countStacks i = j := by
    rintro ⟨i, hi⟩
    have hp : ∀ i, countStacks i = Port.count ∨ (countStacks i).val < 16 := by decide
    rcases hp i with hiCount | hiLow
    · exact hjo (hi.symm.trans hiCount)
    · have hv := congrArg (fun p : Fin 64 => p.val) hi
      omega
  have h := GreedyRoundFrame.result_frame (registers (by decide)) countStacks 0 1
    workStacks workRegisters (afterCopy a Port.active 0 0 1) (countOutput s.card) j hnot
    (GreedyRoundActivePhase.high_not_work j (by omega))
  have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
  simpa [countResult, afterCopy, StackRoutines.copyStacks, hj0] using h

theorem indicesResult_work {m : ℕ} (s : Finset (Fin m)) (a : Data) :
    (∀ j ∈ workStacks, (indicesResult s a).stacks j = []) ∧
      (∀ j ∈ workRegisters, (indicesResult s a).regs j = false) := by
  constructor
  · intro j hj
    exact GreedyRoundFrame.result_cleared (registers (by decide)) indicesStacks 0 1
      workStacks workRegisters (afterCopy a Port.active Port.vertices 0 1)
      (indexOutput (GreedyActiveIndexSemantics.mask s)) j hj
  · intro j hj
    exact CallWorkspace.reset_register 0 1 workStacks workRegisters _ j hj

theorem countResult_work {m : ℕ} (s : Finset (Fin m)) (a : Data) :
    (∀ j ∈ workStacks, (countResult s a).stacks j = []) ∧
      (∀ j ∈ workRegisters, (countResult s a).regs j = false) := by
  constructor
  · intro j hj
    exact GreedyRoundFrame.result_cleared (registers (by decide)) countStacks 0 1
      workStacks workRegisters (afterCopy a Port.active 0 0 1) (countOutput s.card) j hj
  · intro j hj
    exact CallWorkspace.reset_register 0 1 workStacks workRegisters _ j hj

theorem indicesResult_control {m : ℕ} (s : Finset (Fin m)) (a : Data)
    (j : Fin 20) (hj : 10 ≤ j.val) : (indicesResult s a).regs j = a.regs j := by
  have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
  have hj1 : j ≠ 1 := by intro hh; subst j; simp at hj
  have hnot : ¬∃ i, registers (by decide : 4 ≤ 20) i = j := by
    rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    have hi' := i.isLt
    change i.val = j.val at hval
    omega
  have h := GreedyRoundFrame.result_register_frame (registers (by decide)) indicesStacks 0 1
    workStacks workRegisters (afterCopy a Port.active Port.vertices 0 1)
    (indexOutput (GreedyActiveIndexSemantics.mask s)) j hj0 hj1
    (GreedyRoundActivePhase.high_not_workRegisters j hj) hnot
  simpa [indicesResult, afterCopy, readRegs, hj0, hj1] using h

theorem countResult_control {m : ℕ} (s : Finset (Fin m)) (a : Data)
    (j : Fin 20) (hj : 10 ≤ j.val) : (countResult s a).regs j = a.regs j := by
  have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
  have hj1 : j ≠ 1 := by intro hh; subst j; simp at hj
  have hnot : ¬∃ i, registers (by decide : 2 ≤ 20) i = j := by
    rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    have hi' := i.isLt
    change i.val = j.val at hval
    omega
  have h := GreedyRoundFrame.result_register_frame (registers (by decide)) countStacks 0 1
    workStacks workRegisters (afterCopy a Port.active 0 0 1) (countOutput s.card) j hj0 hj1
    (GreedyRoundActivePhase.high_not_workRegisters j hj) hnot
  simpa [countResult, afterCopy, readRegs, hj0, hj1] using h

end Sudoku.GreedyRoundProgram
