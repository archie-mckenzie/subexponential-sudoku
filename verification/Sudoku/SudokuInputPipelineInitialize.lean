import Sudoku.SudokuInputPipelineArithmetic
import Sudoku.SudokuBoardEncoding

/-! Native initialization from the serialized Sudoku board, including its
physical copy, header parsing, unary width arithmetic, and binary length count. -/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open SubexpIndexWidthProgram (unary)

private theorem reg2_injective : Function.Injective reg2 := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

private theorem reg3_injective' : Function.Injective reg3 := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

private def headerState (d : Data) : State 2 2 :=
  ⟨fun r => d.regs (reg2 r), SudokuHeaderProgram.stackState (d.stacks 0) (d.stacks 16)⟩

private theorem header_embedding (d : Data) :
    embedState reg2 (![0, 16] : Fin 2 → Fin 40) d (headerState d) = d := by
  apply embedState_eq reg2 _ reg2_injective (by decide)
  · intro i; rfl
  · intro i; fin_cases i <;> rfl
  · intro _ _; rfl
  · intro _ _; rfl

/-- The header parser runs on its actual two assigned stacks. -/
theorem header_eval (b : ℕ) (suffix : List Bool) (d : Data)
    (h0 : d.stacks 0 = Encoding.encodeNat b ++ suffix) (h16 : d.stacks 16 = []) :
    ∃ e, Eval header (4 * b + 4) d e ∧
      e.stacks = Function.update (Function.update d.stacks 0 suffix) 16 (unary b) := by
  obtain ⟨rf, ht⟩ := SudokuHeaderProgram.run b (headerState d).regs suffix []
  let final : State 2 2 := ⟨rf, SudokuHeaderProgram.stackState suffix (unary b)⟩
  have ht' : Trace SudokuHeaderProgram.program (4 * b + 4)
      ((headerState d).withPC (some SudokuHeaderProgram.program.entry))
      (final.withPC none) := by
    simpa [headerState, SudokuHeaderProgram.cfg, final, h0, h16, unary,
      StructuredProgram.State.withPC, SudokuHeaderProgram.program] using ht
  have he := eval_call_lifted SudokuHeaderProgram.program reg2
    (![0, 16] : Fin 2 → Fin 40) d reg2_injective (by decide) ht'
  rw [header_embedding] at he
  refine ⟨_, he, ?_⟩
  funext j
  by_cases hj0 : j = 0
  · subst j
    have hh := embedState_stack reg2 (![0, 16] : Fin 2 → Fin 40) d final
      (by decide) (0 : Fin 2)
    simpa [final, SudokuHeaderProgram.stackState] using hh
  by_cases hj16 : j = 16
  · subst j
    have hh := embedState_stack reg2 (![0, 16] : Fin 2 → Fin 40) d final
      (by decide) (1 : Fin 2)
    simpa [final, SudokuHeaderProgram.stackState] using hh
  · have hout : ¬ ∃ i : Fin 2, (![0, 16] : Fin 2 → Fin 40) i = j := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi <;> subst j <;> contradiction
    simpa [hj0, hj16] using
      embedState_stack_frame reg2 (![0, 16] : Fin 2 → Fin 40) d final j hout

private def lengthInitial (word : List Bool) : State 3 3 :=
  StructuredProgram.ioState 0 word

private def lengthFinal (word : List Bool) : State 3 3 :=
  StructuredProgram.ioState 1 word

private theorem count_embedding (d : Data) (word : List Bool)
    (hr : d.regs = fun _ => false) (h16 : d.stacks 16 = word)
    (h37 : d.stacks 37 = []) (h36 : d.stacks 36 = []) :
    embedState reg3 (![16, 37, 36] : Fin 3 → Fin 40) d (lengthInitial word) = d := by
  apply embedState_eq reg3 _ reg3_injective' (by decide)
  · intro i; simp [hr, lengthInitial, StructuredProgram.ioState]
  · intro i
    fin_cases i <;> simp [lengthInitial, StructuredProgram.ioState, h16, h37, h36]
  · intro _ _; rfl
  · intro _ _; rfl

/-- The binary requirement count is produced by the fixed incrementing length
program. Every consumed unary token and binary carry is included in the cost. -/
theorem countWidth_eval (word : List Bool) (d : Data)
    (hr : d.regs = fun _ => false) (h16 : d.stacks 16 = word)
    (h37 : d.stacks 37 = []) (h36 : d.stacks 36 = []) :
    ∃ (t : ℕ) (nBinary : List Bool) (e : Data), Eval countWidth t d e ∧
      e.stacks = Function.update (Function.update d.stacks 16 []) 37 nBinary ∧
      BinaryArithmetic.toNat nBinary = word.length ∧ nBinary.length ≤ word.length ∧
      t ≤ word.length * (8 * word.length + 10) + 3 := by
  obtain ⟨nb, hv, hlen, t, ht, htrace⟩ := CounterPrograms.length_correct word
  have htrace' : Trace CounterPrograms.lengthProgram t
      ((lengthInitial word).withPC (some CounterPrograms.lengthProgram.entry))
      ((lengthFinal nb).withPC none) := htrace
  have he := eval_call_lifted CounterPrograms.lengthProgram reg3
    (![16, 37, 36] : Fin 3 → Fin 40) d reg3_injective' (by decide) htrace'
  rw [count_embedding d word hr h16 h37 h36] at he
  refine ⟨t, nb, _, he, ?_, ?_, hlen, ht⟩
  · funext j
    by_cases hj16 : j = 16
    · subst j
      have hh := embedState_stack reg3 (![16, 37, 36] : Fin 3 → Fin 40) d (lengthFinal nb)
        (by decide) (0 : Fin 3)
      simpa [lengthFinal, StructuredProgram.ioState] using hh
    by_cases hj37 : j = 37
    · subst j
      have hh := embedState_stack reg3 (![16, 37, 36] : Fin 3 → Fin 40) d (lengthFinal nb)
        (by decide) (1 : Fin 3)
      simpa [lengthFinal, StructuredProgram.ioState] using hh
    by_cases hj36 : j = 36
    · subst j
      have hh := embedState_stack reg3 (![16, 37, 36] : Fin 3 → Fin 40) d (lengthFinal nb)
        (by decide) (2 : Fin 3)
      simpa [lengthFinal, StructuredProgram.ioState, h36] using hh
    · have hout : ¬ ∃ i : Fin 3, (![16, 37, 36] : Fin 3 → Fin 40) i = j := by
        rintro ⟨i, hi⟩
        fin_cases i <;> simp at hi <;> subst j <;> contradiction
      simpa [hj16, hj37] using embedState_stack_frame reg3
        (![16, 37, 36] : Fin 3 → Fin 40) d (lengthFinal nb) j hout
  · simpa [← CounterPrograms.value_eq_toNat] using hv

def initializedStacks (b : ℕ) (board nBinary : List Bool) : Fin 40 → List Bool :=
  fun j => if j = 0 then unary b else if j = 1 then [false] else if j = 15 then board
    else if j = 37 then nBinary else if j = 38 then unary (4 * b ^ 4) else []

theorem initializedStacks_ready (b : ℕ) (board nBinary : List Bool) (d : Data)
    (hs : d.stacks = initializedStacks b board nBinary)
    (hn : BinaryArithmetic.toNat nBinary = 4 * b ^ 4) :
    MasksReady b board nBinary d ∧ d.stacks 1 = [false] ∧ d.stacks 39 = [] := by
  refine ⟨⟨⟨?_, ?_, ?_, hn, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · simp [hs, initializedStacks, unary]
  · simp [hs, initializedStacks]
  · simp [hs, initializedStacks]
  · intro i
    fin_cases i <;> simp [hs, initializedStacks, SudokuCandidateIteratorProgram.coordinate]
  · intro i
    fin_cases i <;> simp [hs, initializedStacks, SudokuCandidateIteratorProgram.remaining]
  · intro j
    by_cases h0 : j = 0; · exact Or.inl h0
    by_cases h1 : j = 1; · exact Or.inr (Or.inl h1)
    by_cases h15 : j = 15; · exact Or.inr (Or.inr (Or.inl h15))
    by_cases h17 : j = 17; · exact Or.inr (Or.inr (Or.inr (Or.inl h17)))
    by_cases h37 : j = 37; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
    by_cases h38 : j = 38; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38)))))
    by_cases h39 : j = 39
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h39))))))
    · simp [hs, initializedStacks, h0, h1, h15, h17, h37, h38, h39]
  · simp [hs, initializedStacks]
  · simp [hs, initializedStacks, unary]
  · simp [hs, initializedStacks]
  · simp [hs, initializedStacks]

theorem initialize_arithmetic_budget (b : ℕ) :
    SudokuScopeArithmeticProgram.cost b 4 0 0 0 0 ≤ 256 * (b + 1) ^ 4 := by
  unfold SudokuScopeArithmeticProgram.cost SudokuScopeArithmeticProgram.roundCost
  ring_nf
  omega

/-- A single actual execution from the serialized board to the complete
first-pass invariant. The width counter is constructed, not supplied. -/
theorem initialize_eval {b : ℕ} (board : Board b) :
    ∃ (t : ℕ) (nBinary : List Bool) (e : Data), Eval initializeInput t
      (StructuredProgram.ioState 0 (InputIndices.boardWire board)) e ∧
      MasksReady b (InputIndices.boardWire board) nBinary e ∧
      e.stacks 1 = [false] ∧ e.stacks 39 = [] ∧
      nBinary.length ≤ 4 * b ^ 4 ∧ t ≤ 2000 * (b + 1) ^ 8 := by
  let wire := InputIndices.boardWire board
  let suffix := Encoding.encodeList Encoding.encodeNat (InputIndices.boardCodes board)
  let a : Data := StructuredProgram.ioState 0 wire
  let a1 := afterCopy a 0 15 0 1
  have hcopy := copy_eval a 0 15 2 0 1 (by decide) (by decide) (by decide) (by decide)
    (by simp [a, StructuredProgram.ioState])
  obtain ⟨a2, hheader, hs2⟩ := header_eval b suffix a1
    (by simp [a1, afterCopy, StackRoutines.copyStacks, a, StructuredProgram.ioState,
      wire, InputIndices.boardWire, suffix])
    (by simp [a1, afterCopy, StackRoutines.copyStacks, a, StructuredProgram.ioState])
  let a3 : Data := ⟨readRegs a2.regs 0 1 none, Function.update a2.stacks 0 []⟩
  have hclear : Eval (clear 0) (2 * (a2.stacks 0).length + 3) a2 a3 :=
    .call _ (ListRegisterProgram.clear_run 0 0 1 a2.regs a2.stacks)
  let a4 := afterTransfer a3 16 0 0 1
  have htransfer := transfer_eval a3 16 0 0 1 (by decide) (by decide)
  let a5 := pushed 1 false a4
  have hpush := push_eval 1 false a4
  have hs5 : a5.stacks = fun j =>
      if j = 0 then unary b else if j = 1 then [false] else if j = 15 then wire else [] := by
    funext j
    fin_cases j <;>
      simp [a5, pushed, a4, afterTransfer, StackRoutines.transferStacks, a3,
        hs2, a1, afterCopy, StackRoutines.copyStacks, a, StructuredProgram.ioState, unary]
  obtain ⟨tp, a6, hpack, hs6, _, htp⟩ := pack_eval 38 4 b ![16, 26, 27, 29]
    (fun _ => 0) a5 (by decide) (by simp [hs5, unary]) (by simp [hs5, unary])
    (by simp [hs5, unary]) (by simp [hs5, unary]) (by simp [hs5, unary])
    (by intro i; fin_cases i <;> simp [hs5, unary])
  have hwidth : InputIndices.pack4 b 4 0 0 0 0 = 4 * b ^ 4 := by
    unfold InputIndices.pack4
    ring
  rw [hwidth] at hs6
  let a7 := afterCopy a6 38 16 0 1
  have hcopyN := copy_eval a6 38 16 2 0 1 (by decide) (by decide) (by decide) (by decide)
    (by simp [hs6, hs5])
  let a8 := RegisterResetProgram.zeroed a7
  have hreset := RegisterResetProgram.all_eval a7
  obtain ⟨tc, nb, e, hcount, hse, hnb, hnbLen, htc⟩ := countWidth_eval
    (unary (4 * b ^ 4)) a8 rfl
    (by simp [a8, RegisterResetProgram.zeroed, a7, afterCopy, StackRoutines.copyStacks, hs6, hs5])
    (by simp [a8, RegisterResetProgram.zeroed, a7, afterCopy, StackRoutines.copyStacks, hs6, hs5])
    (by simp [a8, RegisterResetProgram.zeroed, a7, afterCopy, StackRoutines.copyStacks, hs6, hs5])
  have hfinal : e.stacks = initializedStacks b wire nb := by
    rw [hse]
    funext j
    fin_cases j <;>
      simp [initializedStacks, a8, RegisterResetProgram.zeroed, a7, afterCopy,
        StackRoutines.copyStacks, hs6, hs5]
  have hready := initializedStacks_ready b wire nb e hfinal (by simpa [unary] using hnb)
  have hall := hcopy.seq (hheader.seq (hclear.seq (htransfer.seq
    (hpush.seq (hpack.seq (hcopyN.seq (hreset.seq (hcount.seq (.base (.skip e))))))))))
  change Eval initializeInput _ a e at hall
  refine ⟨_, nb, e, hall, hready.1, hready.2.1, hready.2.2, by simpa [unary] using hnbLen, ?_⟩
  have hw : wire.length ≤ b + 2 + (2 * b ^ 2 + 4) * b ^ 4 :=
    InputIndices.boardWire_length_le board
  have hsw : suffix.length ≤ wire.length := by
    change suffix.length ≤ (Encoding.encodeNat b ++ suffix).length
    simp
  have hpc := initialize_arithmetic_budget b
  have h20 : a2.stacks 0 = suffix := by simp [hs2]
  have h316 : a3.stacks 16 = unary b := by simp [a3, hs2]
  have h638 : a6.stacks 38 = unary (4 * b ^ 4) := by simp [hs6]
  simp only [a, StructuredProgram.ioState, ite_true, h20, h316, h638,
    unary, List.length_replicate] at *
  have hpoly :
      9 * (b + 2 + (2 * b ^ 2 + 4) * b ^ 4) + 7 * b +
        (4 * b ^ 4) * (8 * (4 * b ^ 4) + 10) + 7 * (4 * b ^ 4) +
        256 * (b + 1) ^ 4 + 42 ≤
          2000 * (b + 1) ^ 8 := by
    ring_nf
    omega
  omega


/-- Primitive-tape execution from the real serialized board input. The
compiler coefficient belongs to this single fixed initializer program. -/
theorem initialize_primitive {b : ℕ} (board : Board b) :
    let p := compiled initializeInput 0 39
    ∃ (nBinary : List Bool) (e : Data),
      Computation.RunsIn (primitive p).step
        (primitiveOverhead p * (2000 * (b + 1) ^ 8 + 1))
        (primitiveCfg p (initial p (InputIndices.boardWire board)))
        (primitiveCfg p (e.withPC none)) ∧
      MasksReady b (InputIndices.boardWire board) nBinary e ∧
      e.stacks 1 = [false] ∧ e.stacks 39 = [] ∧ nBinary.length ≤ 4 * b ^ 4 := by
  obtain ⟨t, nb, e, he, hready, ho, h39, hlen, ht⟩ := initialize_eval board
  refine ⟨nb, e, ?_, hready, ho, h39, hlen⟩
  have hh := compiled_halt_trace he 0 39
  exact primitive_execution _ ⟨t + 1, Nat.add_le_add_right ht 1, hh⟩

end Sudoku.SudokuInputPipelineProgram
