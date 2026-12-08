import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler

/-! A direct width-one compiler. The scanned primitive symbol already is the
optional Boolean stack top. A push or nonempty pop issues its first physical
action immediately and uses one continuation to finish. Empty pop preserves
the blank head in place. All register computation is finite control. -/

namespace Sudoku.Frontier.MachineCompiler

open OAI.Algorithms.SubexponentialSAT
open Computation StackCompiler StackMachine
open SqrtLogSpace

variable {r s l : ℕ}

abbrev Phase (r s l : ℕ) := GuardedCompiler.State r l ⊕ (Fin s × GuardedCompiler.State r l × Option Bool)

/-- The optional continuation bit distinguishes a push write from a pop move. -/
def controller (p : BitProgram.Program r s l) : Controller (Phase r s l) s where
  inputTape := p.inputStack
  start := .inl (p.entry, fun _ => false)
  scan
    | .inl q => GuardedCompiler.selected p q
    | .inr (k, _, _) => k
  transition
    | .inl q, top =>
      match GuardedCompiler.transition p q top with
      | .inl b => .inl b
      | .inr (q', .keep) => .inr (.inl q', .write top)
      | .inr (q', .push bit) => .inr (.inr (GuardedCompiler.selected p q, q', some bit), .move .left)
      | .inr (q', .pop) => .inr (.inr (GuardedCompiler.selected p q, q', none), .write none)
    | .inr (_, q', some bit), _ => .inr (.inl q', .write (some bit))
    | .inr (_, q', none), _ => .inr (.inl q', .move .right)

abbrev StackConfig (r s l : ℕ) := StackCfg (GuardedCompiler.State r l) (fun _ : Fin s => Bool)

def encode (a : StackConfig r s l) : ControlCfg (Phase r s l) s :=
  ⟨a.state.map id Sum.inl, fun i => dataTape (a.stk i)⟩

private theorem tape_update (words : Fin s → List Bool) (k : Fin s) (w : List Bool) :
    (fun i => dataTape ((Function.update words k w) i)) =
      Function.update (fun i => dataTape (words i)) k (dataTape w) :=
  Function.comp_update dataTape words k w

def stepCost (p : BitProgram.Program r s l) (a : StackConfig r s l) : ℕ :=
  match a.state with
  | .inl _ => 0
  | .inr q =>
    match GuardedCompiler.transition p q (a.stk (GuardedCompiler.selected p q)).head? with
    | .inl _ | .inr (_, .keep) => 1
    | .inr (_, .push _) | .inr (_, .pop) => 2

theorem step_trace (p : BitProgram.Program r s l) {a b : StackConfig r s l}
    (h : stackStep (GuardedCompiler.stackProgram p) a = some b) :
    Trace (controlStep (controller p)) (stepCost p a) (encode a) (encode b) := by
  rcases a with ⟨state, words⟩
  cases state with
  | inl ans => cases h
  | inr q =>
    let k := GuardedCompiler.selected p q
    let tapes := fun i => dataTape (words i)
    simp only [stepCost]
    change Trace _ (match GuardedCompiler.transition p q (words k).head? with | .inl _ | .inr (_, .keep) => 1 | .inr (_, .push _) | .inr (_, .pop) => 2) _ _
    cases ht : GuardedCompiler.transition p q (words k).head? with
    | inl res =>
      simp only [stackStep, GuardedCompiler.stackProgram, show GuardedCompiler.selected p q = k from rfl, ht,
        Option.some.injEq] at h
      subst b
      refine .cons ?_ (.refl _)
      apply controlStep_halt
      simp only [controller, GuardedCompiler.dataTape_head, show GuardedCompiler.selected p q = k from rfl, ht, id_eq]
    | inr pair =>
      rcases pair with ⟨q', op⟩
      simp only [stackStep, GuardedCompiler.stackProgram, show GuardedCompiler.selected p q = k from rfl, ht,
        Option.some.injEq] at h
      subst b
      cases op with
      | keep =>
        simp only [Mutation.apply, Function.update_eq_self]
        refine .cons ?_ (.refl _)
        apply controlStep_write_self
        simp only [controller, GuardedCompiler.dataTape_head, show GuardedCompiler.selected p q = k from rfl, ht]
      | push bit =>
        let mid : Phase r s l := .inr (k, q', some bit)
        have first := controlStep_action (controller p) (.inl q) mid (.move .left) tapes
          (by simp only [controller, tapes, GuardedCompiler.dataTape_head, show GuardedCompiler.selected p q = k from rfl,
                         ht, mid])
        have second := controlStep_action (controller p) mid (.inl q') (.write (some bit))
          (Function.update tapes k ((tapes k).move .left)) rfl
        refine .cons first (.cons ?_ (.refl _))
        simpa only [controller, mid, applyAction, Function.update_self, Function.update_idem,
          tapes, push_bit, encode, Sum.map_inr, Mutation.apply, tape_update,
          show GuardedCompiler.selected p q = k from rfl] using second
      | pop =>
        have nonempty : words k ≠ [] := by
          intro he
          rw [he] at ht
          exact GuardedCompiler.transition_empty_ne_pop p q q' ht
        obtain ⟨bit, bits, he⟩ := List.exists_cons_of_ne_nil nonempty
        let mid : Phase r s l := .inr (k, q', none)
        have first := controlStep_action (controller p) (.inl q) mid (.write none) tapes
          (by simp only [controller, tapes, GuardedCompiler.dataTape_head, show GuardedCompiler.selected p q = k from rfl,
                         ht, mid])
        have second := controlStep_action (controller p) mid (.inl q') (.move .right)
          (Function.update tapes k ((tapes k).write none)) rfl
        refine .cons first (.cons ?_ (.refl _))
        simpa only [controller, mid, applyAction, Function.update_self, Function.update_idem,
          tapes, he, pop_bit, encode, Sum.map_inr, Mutation.apply, List.tail_cons,
          tape_update, show GuardedCompiler.selected p q = k from rfl] using second

theorem stepCost_le (p : BitProgram.Program r s l) (a : StackConfig r s l) :
    stepCost p a ≤ 2 := by
  unfold stepCost
  split
  · decide
  · split <;> decide

theorem step_simulation (p : BitProgram.Program r s l) {a b : StackConfig r s l}
    (h : stackStep (GuardedCompiler.stackProgram p) a = some b) :
    RunsIn (controlStep (controller p)) 2 (encode a) (encode b) :=
  ⟨stepCost p a, stepCost_le p a, step_trace p h⟩

theorem trace_simulation (p : BitProgram.Program r s l) {a b : StackConfig r s l} {n : ℕ}
    (h : Trace (stackStep (GuardedCompiler.stackProgram p)) n a b) :
    RunsIn (controlStep (controller p)) (2 * n) (encode a) (encode b) := by
  induction h with
  | refl a => exact ⟨0, by simp, .refl _⟩
  | cons h _ ih =>
    simpa only [Nat.mul_succ, Nat.add_comm] using (step_simulation p h).trans ih

noncomputable abbrev primitive (p : BitProgram.Program r s l) : PrimitiveMachine :=
  reindex (Fintype.equivFin (Phase r s l)) (controller p)

noncomputable abbrev config (p : BitProgram.Program r s l) (a : BitProgram.Cfg r s l) :
    (primitive p).Cfg :=
  reindexCfg (Fintype.equivFin (Phase r s l)) (controller p) (encode (GuardedCompiler.stackCfg p a))

theorem initial (p : BitProgram.Program r s l) (input : List Bool) :
    config p (BitProgram.initial p input) = (primitive p).init input := by
  unfold config primitive reindexCfg encode GuardedCompiler.stackCfg BitProgram.initial
    PrimitiveMachine.init reindex
  simp only [controller, Sum.map_inr]
  congr 1
  funext i
  by_cases h : i = p.inputStack <;> simp [h, dataTape]

/-- Both the answer state and the entire designated output tape are checked. -/
theorem primitive_word_execution (p : BitProgram.Program r s l)
    {input output : List Bool} {n : ℕ} {final : BitProgram.Cfg r s l}
    (h : BitProgram.RunsIn p n (BitProgram.initial p input) final)
    (halted : final.pc = none) (hout : final.stacks p.outputStack = output) :
    ∃ c : (primitive p).Cfg,
      RunsIn (primitive p).step (2 * n) ((primitive p).init input) c ∧
      c.state = .inl (output.head?.getD false) ∧
      c.tapes p.outputStack = Turing.Tape.mk₁ (output.map some) := by
  obtain ⟨t, ht, source⟩ := h
  obtain ⟨steps, hsteps, run⟩ := trace_simulation p (GuardedCompiler.stack_trace p source)
  refine ⟨config p final, ⟨steps, hsteps.trans (Nat.mul_le_mul_left 2 ht), ?_⟩, ?_, ?_⟩
  · rw [← initial]
    exact reindex_trace _ _ run
  · simp [config, reindexCfg, encode, GuardedCompiler.stackCfg, halted, hout]
  · change dataTape (final.stacks p.outputStack) = _
    rw [hout]
    rfl

end Sudoku.Frontier.MachineCompiler
