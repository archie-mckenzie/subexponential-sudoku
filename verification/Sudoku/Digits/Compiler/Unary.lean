import OAI.Algorithms.SubexponentialSAT.UnaryForPrograms

/-! A destructive word-length conversion with an exact stack-instruction cost. -/
namespace Sudoku.Frontier.DigitWireLang.Unary

open OAI.Algorithms.SubexponentialSAT
open StructuredCalls
variable {R S : ℕ}

private def pushOne (r : Fin R) (s : Fin S) : Cmd R S :=
  .seq (.base (.atom (.set r true))) (.base (.atom (.push s r)))

private def pushed (r : Fin R) (s : Fin S) (a : StructuredProgram.State R S) :
    StructuredProgram.State R S :=
  ⟨Function.update a.regs r true, Function.update a.stacks s (true :: a.stacks s)⟩

private theorem pushOne_eval (r : Fin R) (s : Fin S) (a : StructuredProgram.State R S) :
    Eval (pushOne r s) 2 a (pushed r s a) := by
  have hs : (StructuredProgram.Atom.push s r).eval ((StructuredProgram.Atom.set r true).eval a) =
      pushed r s a := by
    change (StructuredProgram.State.mk (Function.update a.regs r true)
      (Function.update a.stacks s (((Function.update a.regs r true) r) :: a.stacks s))) = _
    simp [pushed]
  rw [← hs]
  exact (Eval.base (StructuredProgram.Eval.atom (.set r true) a)).seq
    (Eval.base (StructuredProgram.Eval.atom (.push s r) _))

def command (p : UnaryForPrograms.Ports R S) (dst : Fin S) : Cmd R S :=
  UnaryForPrograms.forCmd p (pushOne p.bit dst)

private theorem visits (p : UnaryForPrograms.Ports R S) (dst : Fin S) (h : p.counter ≠ dst)
    (w : List Bool) :
    ∀ a : StructuredProgram.State R S, a.stacks p.counter = w →
      ∃ e, UnaryForPrograms.Visits p (pushOne p.bit dst) (List.replicate w.length 2)
        (4*w.length+2) a e ∧ e.stacks = Function.update (Function.update a.stacks p.counter []) dst
          (List.replicate w.length true ++ a.stacks dst) := by
  induction w with
  | nil =>
    intro a ha
    refine ⟨UnaryForPrograms.popped p a, .done a ha, ?_⟩
    funext j
    by_cases hj : j = dst
    · subst j
      simp [UnaryForPrograms.popped, h.symm]
    · simp [UnaryForPrograms.popped, ha, hj]
  | cons b w ih =>
    intro a ha
    let d := UnaryForPrograms.popped p a
    let e := pushed p.bit dst d
    have hc : e.stacks p.counter = d.stacks p.counter := by simp [e,pushed,h]
    have ht : e.stacks p.counter = w := by simp [hc, d, ha]
    obtain ⟨f, hf, hs⟩ := ih e ht
    refine ⟨f, ?_, ?_⟩
    · have hv := UnaryForPrograms.Visits.step (by simp [ha]) (pushOne_eval p.bit dst d) hc hf
      convert hv using 1 <;> simp [List.replicate_succ]
      all_goals omega
    · rw [hs]
      funext j
      by_cases hj : j = dst
      · subst j
        simp only [Function.update_self, e, pushed, d, UnaryForPrograms.popped_other p a dst h.symm,
          List.length_cons]
        rw [List.replicate_succ']
        simp
      · by_cases hjc : j = p.counter
        · subst j; simp [hj]
        · simp [hj, hjc, e, pushed, d, UnaryForPrograms.popped]

/-- Consume the source and prepend its unary length to the destination. -/
theorem command_eval (p : UnaryForPrograms.Ports R S) (dst : Fin S) (h : p.counter ≠ dst)
    (d : StructuredProgram.State R S) :
    ∃ e, Eval (command p dst) (4 * (d.stacks p.counter).length + 2) d e ∧
      e.stacks = Function.update (Function.update d.stacks p.counter []) dst
        (List.replicate (d.stacks p.counter).length true ++ d.stacks dst) := by
  obtain ⟨e, hrun, hs⟩ := visits p dst h (d.stacks p.counter) d rfl
  exact ⟨e, hrun.eval, hs⟩

end Sudoku.Frontier.DigitWireLang.Unary
