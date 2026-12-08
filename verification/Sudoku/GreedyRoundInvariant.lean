import Sudoku.GreedyRoundProgram

/-!
Uniform round-boundary storage invariant. The live-bit bound includes the
outer fingerprint enumerator's preserved frame, output and source words.
The real counter read only removes a bit, so it preserves this bound.
-/

namespace Sudoku.GreedyRoundInvariant

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyRoundProgram
open scoped BigOperators

structure Boundary {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (st : GreedyContainers.State (Fin m))
    (liveBound : ℕ) (a : Data) : Prop where
  represented : Represents ground target rows ell d st a
  live : stackBits a.stacks ≤ liveBound

theorem familyWire_length {m : ℕ} (rows : List (Finset (Fin m))) :
    (familyWire rows).length = (2 * m + 2) * rows.length + 1 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change (Encoding.encodeList id (GreedyColumnSemantics.incidenceRow row ::
      rows.map GreedyColumnSemantics.incidenceRow)).length = _
    rw [Encoding.length_encodeList_cons]
    simp only [id_eq]
    rw [GreedyColumnSemantics.incidenceRow_length]
    change 2 * m + 2 + (familyWire rows).length = _
    rw [ih]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

def readCounter (a : Data) : Data := SqrtLog.HashSelectProgram.readCounterState loopPorts a

theorem readCounter_stack (a : Data) (j : Fin 64) (hj : j ≠ Port.fuel) :
    (readCounter a).stacks j = a.stacks j := by
  simp [readCounter, SqrtLog.HashSelectProgram.readCounterState, loopPorts, hj]

theorem readCounter_register (a : Data) (j : Fin 20) (h18 : j ≠ 18) (h19 : j ≠ 19) :
    (readCounter a).regs j = a.regs j := by
  exact StackRoutines.readRegs_frame a.regs 18 19 j _ h18 h19

theorem readCounter_bits_le (a : Data) : stackBits (readCounter a).stacks ≤ stackBits a.stacks := by
  have h := stackBits_update a.stacks Port.fuel (a.stacks Port.fuel).tail
  have ht : (a.stacks Port.fuel).tail.length ≤ (a.stacks Port.fuel).length := by
    cases a.stacks Port.fuel <;> simp
  change stackBits (Function.update a.stacks Port.fuel (a.stacks Port.fuel).tail) ≤ _
  omega

/-- The loop's actual one-bit counter read preserves the represented state
and cannot increase the complete caller-plus-callee live-bit count. -/
theorem read_preserves {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (st : GreedyContainers.State (Fin m))
    (B : ℕ) (a : Data) (h : Boundary ground target rows ell d st B a) :
    Boundary ground target rows ell d st B (readCounter a) := by
  rcases h.represented with ⟨hf, ha, hr, hg, ht, hk, he, hc, hz⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (readCounter_bits_le a).trans h.live⟩
  · exact (readCounter_stack a Port.family (by decide)).trans hf
  · exact (readCounter_stack a Port.accepted (by decide)).trans ha
  · exact (readCounter_stack a Port.rejected (by decide)).trans hr
  · exact (readCounter_stack a Port.ground (by decide)).trans hg
  · exact (readCounter_stack a Port.target (by decide)).trans ht
  · exact (readCounter_stack a Port.threshold (by decide)).trans hk
  · intro j hj
    have hjf : j ≠ Port.fuel := by
      intro hje
      subst j
      exact (by decide : Port.fuel ∉ workStacks ++ roundBuffers) hj
    exact (readCounter_stack a j hjf).trans (he j hj)
  · exact (readCounter_stack a Port.copyScratch (by decide)).trans hc
  · intro j hj
    obtain ⟨i, _, heq⟩ := List.mem_map.mp hj
    have hval := congrArg Fin.val heq
    have hi := i.isLt
    change i.val = j.val at hval
    have h18 : j ≠ 18 := by
      intro heq
      have hv := congrArg (fun p : Fin 20 => p.val) heq
      change j.val = 18 at hv
      omega
    have h19 : j ≠ 19 := by
      intro heq
      have hv := congrArg (fun p : Fin 20 => p.val) heq
      change j.val = 19 at hv
      omega
    exact (readCounter_register a j h18 h19).trans (hz j hj)

/-- Boundary storage is unchanged when only fixed-width accepted/rejected
masks change and the remaining ports are preserved or remain empty. -/
theorem stackBits_eq_of_boundary {m : ℕ} (a b : Data)
    (ha : (a.stacks Port.accepted).length = m)
    (hb : (b.stacks Port.accepted).length = m)
    (hra : (a.stacks Port.rejected).length = m)
    (hrb : (b.stacks Port.rejected).length = m)
    (hzeroa : ∀ j ∈ workStacks ++ roundBuffers, a.stacks j = [])
    (hzerob : ∀ j ∈ workStacks ++ roundBuffers, b.stacks j = [])
    (hframe : ∀ j, j ≠ Port.accepted → j ≠ Port.rejected →
      j ∉ workStacks ++ roundBuffers → b.stacks j = a.stacks j) :
    stackBits b.stacks = stackBits a.stacks := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hA : j = Port.accepted
  · subst j; omega
  by_cases hR : j = Port.rejected
  · subst j; omega
  by_cases hz : j ∈ workStacks ++ roundBuffers
  · rw [hzeroa j hz, hzerob j hz]
  · rw [hframe j hA hR hz]

/-- The structured execution itself certifies the intermediate live-bit
bound: one instruction allocates at most one Boolean symbol. -/
theorem eval_bits_le {c : Code} {n : ℕ} {a b : Data} (h : Eval c n a b) :
    stackBits b.stacks ≤ stackBits a.stacks + n := by
  have ht := StructuredCalls.compiled_trace h (0 : Fin 64) 0
  have hb := BitProgram.trace_dataBits (StructuredCalls.compiled c (0 : Fin 64) 0) ht
  change stackBits b.stacks ≤ stackBits a.stacks + n at hb
  exact hb

theorem clearWork_time_le (a : Data) :
    CallWorkspace.clearTime 0 1 workStacks a + workRegisters.length ≤
      32 * stackBits a.stacks + 58 := by
  have h := CallWorkspace.reset_time_le (0 : Fin 20) 1 workStacks workRegisters a
  have hs := GreedyRoundFrame.list_lengths_le workStacks a.stacks (stackBits a.stacks)
    (fun j => GreedyRoundFrame.stack_length_le a.stacks j)
  simp only [workStacks, workRegisters, List.length_map, List.length_finRange] at h hs ⊢
  omega

theorem finishRound_time_le (a : Data) :
    CallWorkspace.clearTime 0 1 (workStacks ++ roundBuffers) a + workRegisters.length ≤
      44 * stackBits a.stacks + 76 := by
  have h := CallWorkspace.reset_time_le (0 : Fin 20) 1 (workStacks ++ roundBuffers) workRegisters a
  have hs := GreedyRoundFrame.list_lengths_le (workStacks ++ roundBuffers) a.stacks
    (stackBits a.stacks) (fun j => GreedyRoundFrame.stack_length_le a.stacks j)
  simp only [workStacks, workRegisters, roundBuffers, List.length_map,
    List.length_finRange, List.length_append, List.length_cons, List.length_nil] at h hs ⊢
  omega

end Sudoku.GreedyRoundInvariant
