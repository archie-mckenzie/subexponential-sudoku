import Sudoku.GreedyRoundPreparation
import Sudoku.GreedyRoundQuery

/-!
Composition of the concrete phases into one round and the fixed fuel loop.
The round contract below is instantiated by actual phase executions. Its
runtime bound is uniform in the represented state and target fingerprint.
-/

namespace Sudoku.GreedyRoundCorrectness

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyRoundProgram GreedyRoundInvariant

abbrev tailCommand : Code := .seq (.ite 3 queryRound (.base .skip)) finishRound

theorem append_preparation {n k : ℕ} {a b c : Data}
    (hp : Eval GreedyRoundPreparation.command n a b) (ht : Eval tailCommand k b c) :
    Eval GreedyRoundProgram.command (n + k) a c := by
  cases hp with
  | @seq _ _ n₁ nrest _ mid _ h₁ hrest =>
    cases hrest with
    | @seq _ _ n₂ nrest₂ _ mid₂ _ h₂ hrest₂ =>
      cases hrest₂ with
      | @seq _ _ n₃ n₄ _ mid₃ _ h₃ h₄ =>
        simpa only [Nat.add_assoc] using h₁.seq (h₂.seq (h₃.seq (h₄.seq ht)))

theorem true_tail {n : ℕ} {a b : Data} (hg : a.regs 3 = true)
    (h : Eval GreedyRoundQuery.command n a b) : Eval tailCommand (n + 1) a b := by
  cases h with
  | @seq _ _ nq nf _ mid _ hq hf =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Eval.ite_true hg hq).seq hf

structure Result {m : ℕ} (st : GreedyContainers.State (Fin m)) (a b : Data) : Prop where
  accepted : b.stacks Port.accepted = GreedyActiveProgram.mask st.accepted
  rejected : b.stacks Port.rejected = GreedyActiveProgram.mask st.rejected
  frame : ∀ j, j ∉ workStacks ++ roundBuffers → j ≠ Port.accepted → j ≠ Port.rejected →
    b.stacks j = a.stacks j
  empty : ∀ j ∈ workStacks ++ roundBuffers, b.stacks j = []
  registers : ∀ j ∈ workRegisters, b.regs j = false
  control : ∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j

theorem boundary_of_result {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (st next : GreedyContainers.State (Fin m))
    (B : ℕ) (a b : Data) (ha : Boundary ground target rows ell d st B a)
    (hr : Result next a b) : Boundary ground target rows ell d next B b := by
  rcases ha.represented with ⟨hf, hA, hR, hg, ht, hk, he, hc, hz⟩
  have hbits : stackBits b.stacks = stackBits a.stacks :=
    stackBits_eq_of_boundary (m := m) a b
      (by simp [hA, GreedyActiveProgram.mask]) (by simp [hr.accepted, GreedyActiveProgram.mask])
      (by simp [hR, GreedyActiveProgram.mask]) (by simp [hr.rejected, GreedyActiveProgram.mask])
      he hr.empty (fun j hja hjr hj => hr.frame j hj hja hjr)
  refine ⟨⟨?_, hr.accepted, hr.rejected, ?_, ?_, ?_, hr.empty, ?_, hr.registers⟩,
    hbits.le.trans ha.live⟩
  · exact (hr.frame Port.family (by decide) (by decide) (by decide)).trans hf
  · exact (hr.frame Port.ground (by decide) (by decide) (by decide)).trans hg
  · exact (hr.frame Port.target (by decide) (by decide) (by decide)).trans ht
  · exact (hr.frame Port.threshold (by decide) (by decide) (by decide)).trans hk
  · exact (hr.frame Port.copyScratch (by decide) (by decide) (by decide)).trans hc

/-- Every round executes the concrete programs. The only family hypotheses
are the semantic invariants supplied by the bounded-family materializer. -/
theorem round_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (st : GreedyContainers.State (Fin m))
    (B : ℕ) (a : Data) (ha : Boundary ground target rows ell d st B a) :
    ∃ n b, n ≤ GreedyRoundBudget.roundBudget m rows.length B (ell * d) ∧
      Eval GreedyRoundProgram.command n a b ∧
      Result (GreedyControllerProgram.next ground rows.toFinset ell d target st) a b := by
  let active := GreedyContainers.active ground rows.toFinset st
  obtain ⟨p, a₁, hp, hprep, hguard, hactive, hvertices, hframe, hcontrol⟩ :=
    GreedyRoundPreparation.prepare_eval ground target rows ell d st a ha.represented
  change a₁.regs 3 = decide (ell * d < active.card) at hguard
  change a₁.stacks Port.vertices =
    GreedySelectVertexProgram.vertexWire (GreedyActiveIndexSemantics.candidates active) at hvertices
  change p ≤ GreedyRoundBudget.preparationBudget m rows.length (stackBits a.stacks) (ell * d) at hp
  have hp' : p ≤ GreedyRoundBudget.preparationBudget m rows.length B (ell * d) :=
    hp.trans (GreedyRoundBudget.preparationBudget_mono ha.live)
  have hbits := eval_bits_le hprep
  have hlive : stackBits a₁.stacks ≤ B + GreedyRoundBudget.preparationBudget m rows.length B (ell * d) := by
    have hB := ha.live
    omega
  rcases ha.represented with ⟨hfamily, hA, hR, hground, htarget, hthreshold, hempty, hcopy, hregs⟩
  have hprep_frame (j : Fin 64) (hj : j ∉ workStacks ++ roundBuffers) :
      a₁.stacks j = a.stacks j := by
    have hjlow : 16 ≤ j.val := by
      by_contra hh
      exact hj (List.mem_append_left _ ((mem_workStacks j).mpr (by omega)))
    have hja : j ≠ Port.active := by intro he; subst j; exact hj (by decide)
    have hjv : j ≠ Port.vertices := by intro he; subst j; exact hj (by decide)
    have hjc : j ≠ Port.count := by intro he; subst j; exact hj (by decide)
    exact hframe j hjlow hja hjv hjc
  by_cases hcontinue : ell * d < active.card
  · have hg : a₁.regs 3 = true := by simpa [hcontinue] using hguard
    have hlen : (GreedyActiveIndexSemantics.candidates active).length = active.card :=
      GreedyActiveIndexSemantics.candidates_length active
    cases hlist : GreedyActiveIndexSemantics.candidates active with
    | nil =>
      rw [hlist] at hlen
      simp only [List.length_nil] at hlen
      omega
    | cons v tail =>
      have hsorted : (v :: tail).Pairwise (· ≤ ·) := by
        have hs := (GreedyActiveIndexSemantics.candidates_sorted active).imp
          (fun h => le_of_lt h)
        simpa only [hlist] using hs
      have hcount : (v :: tail).length ≤ m := by
        have hc : active.card ≤ m := (Finset.card_le_univ active).trans_eq (Fintype.card_fin m)
        rwa [← hlen, hlist] at hc
      have hv : a₁.stacks Port.vertices = GreedySelectVertexProgram.vertexWire (v :: tail) := by
        simpa only [hlist] using hvertices
      have hpool : a₁.stacks Port.pool = [] :=
        (hframe Port.pool (by decide) (by decide) (by decide) (by decide)).trans
          (hempty Port.pool (by decide))
      have hscores : a₁.stacks Port.scores = [] :=
        (hframe Port.scores (by decide) (by decide) (by decide) (by decide)).trans
          (hempty Port.scores (by decide))
      have hquery : a₁.stacks Port.query = [] :=
        (hframe Port.query (by decide) (by decide) (by decide) (by decide)).trans
          (hempty Port.query (by decide))
      obtain ⟨q, b, hq, hrun, hbA, hbR, hbf, hbe, hbr, hbc⟩ :=
        GreedyRoundQuery.query_eval rows hn st target v tail hsorted hcount a₁
          ((hprep_frame Port.family (by decide)).trans hfamily)
          ((hprep_frame Port.accepted (by decide)).trans hA)
          ((hprep_frame Port.rejected (by decide)).trans hR)
          ((hprep_frame Port.target (by decide)).trans htarget)
          hv hpool hscores hquery ((hprep_frame Port.copyScratch (by decide)).trans hcopy)
      have hq' := hq.trans (GreedyRoundBudget.queryBudget_mono hlive)
      have hset : (v :: tail).toFinset = active := by
        rw [← hlist]
        exact GreedyActiveIndexSemantics.candidates_toFinset active
      have hpoolset := GreedyRoundRepresentations.selected_toFinset rows ell st hsmall
      have hnext : GreedyRoundQuery.next rows st target v tail =
          GreedyControllerProgram.next ground rows.toFinset ell d target st := by
        unfold GreedyRoundQuery.next GreedyRoundQuery.chosen GreedyControllerProgram.next
        simp only [hset, hpoolset,
          show ell * d < (GreedyContainers.active ground rows.toFinset st).card from hcontinue,
          ↓reduceDIte]
        rfl
      have he := append_preparation hprep (true_tail hg hrun)
      refine ⟨_, b, ?_, he, ?_⟩
      · exact (by omega : p + (q + 1) ≤
          GreedyRoundBudget.preparationBudget m rows.length B (ell * d) + 1 +
            GreedyRoundBudget.queryBudget m rows.length
              (B + GreedyRoundBudget.preparationBudget m rows.length B (ell * d))).trans
          (GreedyRoundBudget.query_branch_le_round m rows.length B (ell * d))
      · rw [← hnext]
        refine ⟨hbA, hbR, ?_, hbe, hbr, ?_⟩
        · intro j hj hja hjr
          exact (hbf j hj hja hjr).trans (hprep_frame j hj)
        · intro j hj
          exact (hbc j hj).trans (hcontrol j hj)
  · have hg : a₁.regs 3 = false := by simpa [hcontinue] using hguard
    obtain ⟨q, b, hq, he, hwork, hregs', hframe', hcontrol', hbits'⟩ :=
      GreedyRoundResetPhase.stopped_eval a₁ hg
    have hq' : q ≤ GreedyRoundBudget.finishCost
        (B + GreedyRoundBudget.preparationBudget m rows.length B (ell * d)) + 1 := by
      unfold GreedyRoundBudget.finishCost
      omega
    have hnext : GreedyControllerProgram.next ground rows.toFinset ell d target st = st :=
      GreedyControllerProgram.next_stopped ground rows.toFinset ell d target st hcontinue
    refine ⟨_, b, ?_, append_preparation hprep he, ?_⟩
    · exact (by omega : p + q ≤ GreedyRoundBudget.preparationBudget m rows.length B (ell * d) + 1 +
        GreedyRoundBudget.finishCost
          (B + GreedyRoundBudget.preparationBudget m rows.length B (ell * d))).trans
        (GreedyRoundBudget.stop_branch_le_round m rows.length B (ell * d))
    · rw [hnext]
      refine ⟨?_, ?_, ?_, hwork, hregs', ?_⟩
      · exact (hframe' Port.accepted (by decide)).trans
          ((hprep_frame Port.accepted (by decide)).trans hA)
      · exact (hframe' Port.rejected (by decide)).trans
          ((hprep_frame Port.rejected (by decide)).trans hR)
      · intro j hj hja hjr
        exact (hframe' j hj).trans (hprep_frame j hj)
      · intro j hj
        exact (hcontrol' j hj).trans (hcontrol j hj)

/-- The controller contract is discharged by the complete actual round.
There is no unimplemented execution premise in this theorem. -/
theorem roundSpec {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ) :
    SqrtLog.HashSelectProgram.RoundSpec loopPorts GreedyRoundProgram.command
      (GreedyControllerProgram.next ground rows.toFinset ell d target)
      (fun st a => Boundary ground target rows ell d st B a)
      (GreedyRoundBudget.roundBudget m rows.length B (ell * d)) := by
  constructor
  · intro st a ha
    exact read_preserves ground target rows ell d st B a ha
  · intro st a ha hp
    obtain ⟨n, b, hn', he, hr⟩ := round_eval ground target rows hn ell d hsmall st B a ha
    refine ⟨n, hn', b, boundary_of_result ground target rows ell d st _ B a b ha hr,
      hr.frame Port.fuel (by decide) (by decide) (by decide), ?_, he⟩
    exact (hr.control 19 (by decide)).trans hp

/-- Outer parser flags, serialized input/output words and binary masters
remain in the caller's frame while the inner fuel loop runs. -/
def ExternalFrame (frame a : Data) : Prop :=
  (∀ j, j ∉ workStacks ++ roundBuffers → j ≠ Port.accepted → j ≠ Port.rejected →
    j ≠ Port.fuel → a.stacks j = frame.stacks j) ∧
  (∀ j : Fin 20, 10 ≤ j.val → j ≠ 18 → j ≠ 19 → a.regs j = frame.regs j)

theorem framedRoundSpec {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ) (frame : Data) :
    SqrtLog.HashSelectProgram.RoundSpec loopPorts GreedyRoundProgram.command
      (GreedyControllerProgram.next ground rows.toFinset ell d target)
      (fun st a => Boundary ground target rows ell d st B a ∧ ExternalFrame frame a)
      (GreedyRoundBudget.roundBudget m rows.length B (ell * d)) := by
  constructor
  · intro st a ha
    refine ⟨read_preserves ground target rows ell d st B a ha.1, ?_, ?_⟩
    · intro j hj hA hR hF
      exact (readCounter_stack a j hF).trans (ha.2.1 j hj hA hR hF)
    · intro j hj h18 h19
      exact (readCounter_register a j h18 h19).trans (ha.2.2 j hj h18 h19)
  · intro st a ha hp
    obtain ⟨n, b, hn', he, hr⟩ := round_eval ground target rows hn ell d hsmall st B a ha.1
    refine ⟨n, hn', b, ⟨boundary_of_result ground target rows ell d st _ B a b ha.1 hr,
      ?_, ?_⟩, hr.frame Port.fuel (by decide) (by decide) (by decide),
      (hr.control 19 (by decide)).trans hp, he⟩
    · intro j hj hA hR hF
      exact (hr.frame j hj hA hR).trans (ha.2.1 j hj hA hR hF)
    · intro j hj h18 h19
      exact (hr.control j hj).trans (ha.2.2 j hj h18 h19)

/-- End-to-end execution of the greedy fuel loop, with a bound uniform in
the current accepted/rejected sets, target fingerprint and recovery query. -/
theorem controller_trace {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ)
    (st : GreedyContainers.State (Fin m)) (fuel : List Bool) (a : Data)
    (ha : Boundary ground target rows ell d st B a) (hf : a.stacks Port.fuel = fuel) :
    ∃ n b, n ≤ fuel.length * (GreedyRoundBudget.roundBudget m rows.length B (ell * d) + 2) + 3 ∧
      Boundary ground target rows ell d
        (GreedyContainers.run ground rows.toFinset ell d target fuel.length st).1 B b ∧
      b.stacks Port.fuel = [] ∧
      Trace GreedyRoundProgram.controller n
        (a.withPC (some GreedyRoundProgram.controller.entry)) (b.withPC none) := by
  obtain ⟨n, hn', b, hb, hf', ht⟩ := GreedyControllerProgram.controller_trace
    loopPorts GreedyRoundProgram.command Port.accepted ground rows.toFinset ell d target
    (fun st a => Boundary ground target rows ell d st B a)
    (GreedyRoundBudget.roundBudget m rows.length B (ell * d))
    (roundSpec ground target rows hn ell d hsmall B) st fuel a ha hf
  exact ⟨n, b, hn', hb, hf', ht⟩

theorem controller_trace_framed {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ)
    (st : GreedyContainers.State (Fin m)) (fuel : List Bool) (a : Data)
    (ha : Boundary ground target rows ell d st B a) (hf : a.stacks Port.fuel = fuel) :
    ∃ n b, n ≤ fuel.length * (GreedyRoundBudget.roundBudget m rows.length B (ell * d) + 2) + 3 ∧
      Boundary ground target rows ell d
        (GreedyContainers.run ground rows.toFinset ell d target fuel.length st).1 B b ∧
      ExternalFrame a b ∧ b.stacks Port.fuel = [] ∧
      Trace GreedyRoundProgram.controller n
        (a.withPC (some GreedyRoundProgram.controller.entry)) (b.withPC none) := by
  have hself : ExternalFrame a a := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨n, hn', b, hb, hf', ht⟩ := GreedyControllerProgram.controller_trace
    loopPorts GreedyRoundProgram.command Port.accepted ground rows.toFinset ell d target
    (fun st b => Boundary ground target rows ell d st B b ∧ ExternalFrame a b)
    (GreedyRoundBudget.roundBudget m rows.length B (ell * d))
    (framedRoundSpec ground target rows hn ell d hsmall B a) st fuel a ⟨ha, hself⟩ hf
  exact ⟨n, b, hn', hb.1, hb.2, hf', ht⟩

/-- The same fixed controller executes on the established primitive tape
machine. The compiler factor is constant across every Sudoku dimension. -/
theorem controller_primitive {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ)
    (st : GreedyContainers.State (Fin m)) (fuel : List Bool) (a : Data)
    (ha : Boundary ground target rows ell d st B a) (hf : a.stacks Port.fuel = fuel) :
    ∃ b, Boundary ground target rows ell d
        (GreedyContainers.run ground rows.toFinset ell d target fuel.length st).1 B b ∧
      b.stacks Port.fuel = [] ∧
      Computation.RunsIn (primitive GreedyRoundProgram.controller).step
        (primitiveOverhead GreedyRoundProgram.controller *
          (fuel.length * (10^30 * (B + m + rows.length + ell*d + 1)^4 + 2) + 3))
        (primitiveCfg GreedyRoundProgram.controller
          (a.withPC (some GreedyRoundProgram.controller.entry)))
        (primitiveCfg GreedyRoundProgram.controller (b.withPC none)) := by
  obtain ⟨n, b, hn', hb, hf', ht⟩ := controller_trace ground target rows hn ell d hsmall B st fuel a ha hf
  have hbound := GreedyRoundBudget.roundBudget_le m rows.length B ell d
  have htime : n ≤ fuel.length * (10^30 * (B + m + rows.length + ell*d + 1)^4 + 2) + 3 :=
    hn'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left fuel.length
      (Nat.add_le_add_right hbound 2)) 3)
  exact ⟨b, hb, hf', BitProgram.primitive_execution _ ⟨n, htime, ht⟩⟩

end Sudoku.GreedyRoundCorrectness
