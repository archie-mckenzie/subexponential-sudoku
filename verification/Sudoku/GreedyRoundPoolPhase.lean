import Sudoku.GreedyRoundCalls

/-!
The measured global candidate-pool phase: preserve-copy the family, write
the actual empty-list terminator, execute the concrete family filter, and
erase the work ports. The output preserves the filter's reversed row order.
-/

namespace Sudoku.GreedyRoundPoolPhase

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyRoundProgram

attribute [local simp] Port.family Port.accepted Port.rejected Port.ground Port.target
  Port.threshold Port.fuel Port.active Port.vertices Port.count Port.pool Port.scores
  Port.query Port.copyScratch

def initialized (a : GreedyRoundProgram.Data) : GreedyRoundProgram.Data :=
  ⟨Function.update (Function.update a.regs 0 false) 3 true,
    Function.update a.stacks Port.pool (false :: a.stacks Port.pool)⟩

theorem initialize_eval (a : GreedyRoundProgram.Data) :
    Eval initializePool 3 a (initialized a) := by
  let a₁ : GreedyRoundProgram.Data := ⟨Function.update a.regs 0 false, a.stacks⟩
  let a₂ : GreedyRoundProgram.Data :=
    ⟨a₁.regs, Function.update a.stacks Port.pool (false :: a.stacks Port.pool)⟩
  have h₁ : Eval (atom (.set 0 false)) 1 a a₁ := .base (.atom _ _)
  have h₂ : Eval (atom (.push Port.pool 0)) 1 a₁ a₂ := .base (.atom _ _)
  have h₃ : Eval (atom (.set 3 true)) 1 a₂ (initialized a) := .base (.atom _ _)
  exact h₁.seq (h₂.seq h₃)

def prepared (a : GreedyRoundProgram.Data) : GreedyRoundProgram.Data :=
  initialized (afterCopy a Port.family 7 0 1)

theorem initialized_bits (a : GreedyRoundProgram.Data) :
    stackBits (initialized a).stacks = stackBits a.stacks + 1 := by
  have h := stackBits_update a.stacks Port.pool (false :: a.stacks Port.pool)
  simp only [List.length_cons] at h
  change stackBits (Function.update a.stacks Port.pool (false :: a.stacks Port.pool)) = _
  omega

theorem high_not_work (j : Fin 64) (hj : 16 ≤ j.val) : j ∉ workStacks := by
  intro hm
  obtain ⟨i, _, he⟩ := List.mem_map.mp hm
  have hv := congrArg (fun i : Fin 64 => i.val) he
  have hi := i.isLt
  change i.val = j.val at hv
  omega

theorem high_not_workRegisters (j : Fin 20) (hj : 10 ≤ j.val) :
    j ∉ workRegisters := by
  intro hm
  obtain ⟨i, _, he⟩ := List.mem_map.mp hm
  have hv := congrArg (fun i : Fin 20 => i.val) he
  have hi := i.isLt
  change i.val = j.val at hv
  omega

theorem prepared_high (a : GreedyRoundProgram.Data) (j : Fin 64)
    (hj : 16 ≤ j.val) (hpool : j ≠ Port.pool) :
    (prepared a).stacks j = a.stacks j := by
  have h7 : j ≠ 7 := by intro h; subst j; simp at hj
  simp [prepared, initialized, afterCopy, StackRoutines.copyStacks, hpool, h7]

def budget (m rowCount familyBits liveBits : ℕ) : ℕ :=
  7 * familyBits + 8 + GreedyRoundFrame.invokeBudget
    (4 + rowCount * (42 * m + 40)) (11 * (liveBits + familyBits + 1)) 16 10

/-- The family filter is called on actual copied input and its exact output
is retained on global port 58. The premise concerns data representation only;
the call and its execution are proved from the concrete filter program. -/
theorem buildPool_eval {m : ℕ} (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) (a : GreedyRoundProgram.Data)
    (hfamily : a.stacks Port.family = familyWire rows)
    (haccepted : a.stacks Port.accepted = GreedyActiveProgram.mask st.accepted)
    (hrejected : a.stacks Port.rejected = GreedyActiveProgram.mask st.rejected)
    (hpool : a.stacks Port.pool = [])
    (hwork : ∀ j ∈ workStacks, a.stacks j = [])
    (hcopy : a.stacks Port.copyScratch = []) :
    ∃ t b, t ≤ budget m rows.length (familyWire rows).length (stackBits a.stacks) ∧
      Eval buildPool t a b ∧
      b.stacks Port.pool = familyWire (GreedyRoundRepresentations.selected rows st) ∧
      (∀ j : Fin 64, 16 ≤ j.val → j ≠ Port.pool → b.stacks j = a.stacks j) ∧
      (∀ j ∈ workStacks, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  let a₁ := afterCopy a Port.family 7 0 1
  let a₂ := prepared a
  have h₁ : Eval (copy Port.family 7) (7 * (familyWire rows).length + 5) a a₁ := by
    simpa [a₁, hfamily] using GreedyRoundProgram.copy_eval Port.family 7 a
      (by decide) (by decide) (by decide) hcopy
  have h₂ : Eval initializePool 3 a₁ a₂ := initialize_eval a₁
  let regmap := registers (n := 8) (by decide)
  let small := GreedyRoundFrame.project regmap filterStacks a₂
  let A := GreedyMaskFiltersProgram.mask st.accepted
  let R := GreedyMaskFiltersProgram.mask st.rejected
  let records := GreedyCandidateFilterProgram.rowsCode rows
  have hlocal : small = GreedyMaskCallbackProgram.state small.regs A R []
      (Encoding.encodeList id records) [false] := by
    apply SubexpScanPrimitives.state_ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [small, GreedyRoundFrame.project, filterStacks, a₂, prepared, initialized,
          afterCopy, StackRoutines.copyStacks, GreedyMaskCallbackProgram.state,
          GreedyMaskCallbackProgram.scratchState, A, R, records, hfamily, haccepted,
          hrejected, hpool, familyWire, GreedyCandidateFilterProgram.rowsCode,
          GreedyCandidateFilterProgram.rowCode, GreedyColumnSemantics.incidenceRow,
          GreedyActiveProgram.mask, GreedyMaskFiltersProgram.mask,
          hwork 0 (by decide), hwork 1 (by decide), hwork 2 (by decide),
          hwork 3 (by decide), hwork 6 (by decide), hwork 7 (by decide), hwork 9 (by decide)] <;> rfl
  have hAR : R.length = A.length := by simp [A, R, GreedyMaskFiltersProgram.mask]
  have hvalid : ∀ bits ∈ records, bits.length = A.length := by
    intro bits hbits
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hbits
    simp [A, GreedyMaskFiltersProgram.mask]
  obtain ⟨u, rf, hu, hr0, hr3, hr7, he⟩ :=
    GreedyCandidateFilterProgram.filter_run A R hAR records [] [] small.regs hvalid
  let e := GreedyMaskCallbackProgram.state rf A R [] []
    (Encoding.encodeList id ((records.filter (GreedyCandidateFilterProgram.keep A R)).reverse))
  have hsource : Eval GreedyCandidateFilterProgram.command u small e := by
    rw [hlocal]
    simpa only [List.append_nil, Encoding.encodeList] using he
  have htrace := compiled_halt_trace hsource (7 : Fin 10) 8
  obtain ⟨v, hv, hvexec⟩ := GreedyRoundFrame.invoke_eval_bounded
    GreedyCandidateFilterProgram.program regmap filterStacks 0 1 workStacks workRegisters
    a₂ (registers_injective (by decide)) filterStacks_injective htrace
  let b := GreedyRoundFrame.result regmap filterStacks 0 1 workStacks workRegisters a₂ e
  rw [GreedyRoundFrame.embed_project regmap filterStacks
    (registers_injective (by decide)) filterStacks_injective a₂] at hvexec
  change Eval (.seq filterCall clearWork) v a₂ b at hvexec
  have hall := h₁.seq (h₂.seq hvexec)
  have hpreparedBits : stackBits a₂.stacks =
      stackBits a.stacks + (familyWire rows).length + 1 := by
    simp [a₂, prepared, initialized_bits, GreedyRoundFrame.copy_bits, hfamily]
  have hlocalBits := GreedyRoundFrame.project_bits_le regmap filterStacks a₂
  have hlive : stackBits a₂.stacks + stackBits small.stacks ≤
      11 * (stackBits a.stacks + (familyWire rows).length + 1) := by
    change stackBits small.stacks ≤ 10 * stackBits a₂.stacks at hlocalBits
    omega
  have hbound : u + 1 ≤ 4 + rows.length * (42 * m + 40) := by
    have hu' : u ≤ 3 + rows.length * (42 * m + 40) := by
      simpa [records, GreedyCandidateFilterProgram.rowsCode, A,
        GreedyMaskFiltersProgram.mask] using hu
    omega
  have hbudget : v ≤ GreedyRoundFrame.invokeBudget
      (4 + rows.length * (42 * m + 40))
      (11 * (stackBits a.stacks + (familyWire rows).length + 1)) 16 10 := by
    apply hv.trans
    change GreedyRoundFrame.invokeBudget (u + 1)
      (stackBits a₂.stacks + stackBits small.stacks) 16 10 ≤ _
    unfold GreedyRoundFrame.invokeBudget
    omega
  have heout : e.stacks 8 = familyWire (GreedyRoundRepresentations.selected rows st) := by
    change Encoding.encodeList id
      ((records.filter (GreedyCandidateFilterProgram.keep A R)).reverse) = _
    rw [GreedyCandidateFilterProgram.filter_rowsCode]
    exact congrArg (Encoding.encodeList id)
      (GreedyRoundRepresentations.filtered_output_eq_incidenceRows rows st)
  refine ⟨(7 * (familyWire rows).length + 5) + (3 + v), b, ?_, hall, ?_, ?_, ?_, ?_, ?_⟩
  · unfold budget
    omega
  · exact (GreedyRoundFrame.result_output regmap filterStacks 0 1 workStacks workRegisters
      a₂ e filterStacks_injective (8 : Fin 10) (by decide)).trans heout
  · intro j hj hjpool
    by_cases hjA : j = Port.accepted
    · subst j
      have h := GreedyRoundFrame.result_output regmap filterStacks 0 1 workStacks workRegisters
        a₂ e filterStacks_injective (4 : Fin 10) (by decide)
      exact h.trans haccepted.symm
    · by_cases hjR : j = Port.rejected
      · subst j
        have h := GreedyRoundFrame.result_output regmap filterStacks 0 1 workStacks workRegisters
          a₂ e filterStacks_injective (5 : Fin 10) (by decide)
        exact h.trans hrejected.symm
      · have hnot : ¬ ∃ i, filterStacks i = j := by
          rintro ⟨i, hi⟩
          have hport : filterStacks i = Port.accepted ∨ filterStacks i = Port.rejected ∨
              filterStacks i = Port.pool ∨ (filterStacks i).val < 16 := by
            fin_cases i <;> decide
          rcases hport with h | h | h | h
          · exact hjA (hi.symm.trans h)
          · exact hjR (hi.symm.trans h)
          · exact hjpool (hi.symm.trans h)
          · rw [hi] at h
            omega
        have hkeep := high_not_work j (by omega)
        exact (GreedyRoundFrame.result_frame regmap filterStacks 0 1 workStacks workRegisters
          a₂ e j hnot hkeep).trans (prepared_high a j (by omega) hjpool)
  · intro j hj
    exact GreedyRoundFrame.result_cleared regmap filterStacks 0 1 workStacks workRegisters
      a₂ e j hj
  · intro j hj
    exact CallWorkspace.reset_register 0 1 workStacks workRegisters
      (embedState regmap filterStacks a₂ e) j hj
  · intro j hj
    have h0 : j ≠ 0 := by intro h; subst j; simp at hj
    have h1 : j ≠ 1 := by intro h; subst j; simp at hj
    have h3 : j ≠ 3 := by intro h; subst j; simp at hj
    have hnot : ¬ ∃ i, regmap i = j := by
      rintro ⟨i, hi⟩
      have hv := congrArg (fun i : Fin 20 => i.val) hi
      have hi' := i.isLt
      change i.val = j.val at hv
      omega
    have h := GreedyRoundFrame.result_register_frame regmap filterStacks 0 1
      workStacks workRegisters a₂ e j h0 h1 (high_not_workRegisters j hj) hnot
    exact h.trans (by simp [a₂, prepared, initialized, afterCopy, readRegs, h0, h1, h3])

end Sudoku.GreedyRoundPoolPhase
