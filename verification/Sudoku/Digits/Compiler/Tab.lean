import OAI.Algorithms.SubexponentialSAT.UnaryForPrograms

/-! A tabulation controller pops the unary index before visiting its body.
Indices are visited in descending order, so prefixing each result builds
the ordinary increasing-index concatenation directly. -/
namespace Sudoku.Frontier.DigitWireLang.Tab

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {R S : ℕ}

abbrev Data := StructuredProgram.State
abbrev Word := List Bool

def Frame (counter out : Fin S) (base a : Data R S) : Prop :=
  ∀ j, j ≠ counter → j ≠ out → a.stacks j = base.stacks j

/-- The callback sees the current index in unary on the counter stack. It
can clobber registers, and prefixes its result on the output stack. -/
def Body (p : UnaryForPrograms.Ports R S) (out : Fin S) (body : Cmd R S)
    (base : Data R S) (value : ℕ → Word) (limit cost : ℕ) : Prop :=
  ∀ i, i < limit → ∀ d, Frame p.counter out base d →
    d.stacks p.counter = List.replicate i true →
    ∃ t e, Eval body t d e ∧
      e.stacks = Function.update d.stacks out (value i ++ d.stacks out) ∧ t ≤ cost

private theorem descend (p : UnaryForPrograms.Ports R S) (out : Fin S)
    (hne : out ≠ p.counter) (body : Cmd R S) (base : Data R S)
    (value : ℕ → Word) (limit cost : ℕ) (hbody : Body p out body base value limit cost)
    (n : ℕ) (hn : n ≤ limit) (d : Data R S)
    (hcounter : d.stacks p.counter = List.replicate n true)
    (hframe : Frame p.counter out base d) :
    ∃ costs t e, UnaryForPrograms.Visits p body costs t d e ∧
      Frame p.counter out base e ∧
      e.stacks out = (List.range n).flatMap value ++ d.stacks out ∧
      t ≤ n * (cost + 2) + 2 := by
  induction n generalizing d with
  | zero =>
    have hnil : d.stacks p.counter = [] := by simpa using hcounter
    exact ⟨[], 2, UnaryForPrograms.popped p d, .done d hnil,
      fun j hj ho => (UnaryForPrograms.popped_other p d j hj).trans (hframe j hj ho),
      by simp [UnaryForPrograms.popped_other p d out hne], by simp⟩
  | succ n ih =>
    let a := UnaryForPrograms.popped p d
    have ha : a.stacks p.counter = List.replicate n true := by
      simp [a, hcounter, List.replicate_succ]
    have haf : Frame p.counter out base a := fun j hj ho =>
      (UnaryForPrograms.popped_other p d j hj).trans (hframe j hj ho)
    obtain ⟨u, x, hu, hx, huc⟩ := hbody n hn a haf ha
    have hxc : x.stacks p.counter = a.stacks p.counter := by simp [hx, Ne.symm hne]
    have hxf : Frame p.counter out base x := fun j hj ho => by simpa [hx,ho] using haf j hj ho
    obtain ⟨cs, v, e, hv, hef, heo, hvc⟩ := ih (by omega) x (hxc.trans ha) hxf
    refine ⟨u::cs, u+v+2, e, .step (by simp [hcounter, List.replicate_succ]) hu hxc hv, hef, ?_, ?_⟩
    · simpa [hx, a, UnaryForPrograms.popped_other p d out hne, List.range_succ,
        List.flatMap_append, List.append_assoc] using heo
    · rw [Nat.succ_mul]
      omega

/-- All stack traffic in the descending loop is paid. The index stack is
empty at return, and the remaining environment is physically restored. -/
theorem eval (p : UnaryForPrograms.Ports R S) (out : Fin S) (hne : out ≠ p.counter)
    (body : Cmd R S) (d : Data R S) (value : ℕ → Word) (n cost : ℕ)
    (hcounter : d.stacks p.counter = List.replicate n true)
    (hbody : Body p out body d value n cost) :
    ∃ t e, Eval (UnaryForPrograms.forCmd p body) t d e ∧
      e.stacks = Function.update (Function.update d.stacks p.counter []) out
        ((List.range n).flatMap value ++ d.stacks out) ∧
      t ≤ n * (cost + 2) + 2 := by
  obtain ⟨cs, t, e, he, hef, heo, ht⟩ :=
    descend p out hne body d value n cost hbody n le_rfl d hcounter (fun _ _ _ => rfl)
  refine ⟨t, e, he.eval, ?_, ht⟩
  funext j
  by_cases ho : j = out
  · subst j
    simpa using heo
  by_cases hc : j = p.counter
  · subst j
    simpa [ho] using he.bounds.2.1
  · simpa [ho, hc] using hef j hc ho

end Sudoku.Frontier.DigitWireLang.Tab
