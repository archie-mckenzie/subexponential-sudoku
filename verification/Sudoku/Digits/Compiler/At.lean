import OAI.Algorithms.SubexponentialSAT.UnaryForPrograms
import Sudoku.CallWorkspace

/-! Indexed lookup consumes two temporary words. It advances across the
data once for each bit of the index, reads the next data bit (default false),
and erases the unused suffix. The destination supports prefix accumulation. -/
namespace Sudoku.Frontier.DigitWireLang.At

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {R S : ℕ}

private def advance (p : UnaryForPrograms.Ports R S) (src : Fin S) : Cmd R S :=
  .base (.atom (.pop src p.bit p.flag))

private def advanced (p : UnaryForPrograms.Ports R S) (src : Fin S) (d : State R S) : State R S :=
  ⟨readRegs d.regs p.bit p.flag (d.stacks src).head?,
    Function.update d.stacks src (d.stacks src).tail⟩

private theorem advance_eval (p : UnaryForPrograms.Ports R S) (src : Fin S) (d : State R S) :
    Eval (advance p src) 1 d (advanced p src d) := .base (.atom _ _)

private theorem skip_eval (p : UnaryForPrograms.Ports R S) (src : Fin S) (h : p.counter ≠ src)
    (d : State R S) :
    ∃ e, Eval (UnaryForPrograms.forCmd p (advance p src)) (3*(d.stacks p.counter).length+2) d e ∧
      e.stacks p.counter = [] ∧ e.stacks src = (d.stacks src).drop (d.stacks p.counter).length ∧
      ∀ j, j ≠ p.counter → j ≠ src → e.stacks j = d.stacks j := by
  suffices loop : ∀ (w : List Bool) (a : State R S), a.stacks p.counter = w →
      ∃ costs e, UnaryForPrograms.Visits p (advance p src) costs (3*w.length+2) a e ∧
        e.stacks p.counter = [] ∧ e.stacks src = (a.stacks src).drop w.length ∧
        ∀ j, j ≠ p.counter → j ≠ src → e.stacks j = a.stacks j by
    obtain ⟨costs, e, he, h1, h2, h3⟩ := loop _ d rfl
    exact ⟨e, he.eval, h1, h2, h3⟩
  intro w
  induction w with
  | nil =>
    intro a ha
    refine ⟨[], UnaryForPrograms.popped p a, .done a ha, ?_, ?_, ?_⟩
    · simp [ha]
    · simp [UnaryForPrograms.popped_other p a src h.symm]
    · intro j hj _; exact UnaryForPrograms.popped_other p a j hj
  | cons x w ih =>
    intro a ha
    let b := advanced p src (UnaryForPrograms.popped p a)
    have hcb : b.stacks p.counter = (UnaryForPrograms.popped p a).stacks p.counter := by
      simp [b,advanced,h]
    have hsrc : b.stacks src = (a.stacks src).tail := by
      simp [b, advanced, UnaryForPrograms.popped_other p a src h.symm]
    obtain ⟨costs,e,he,h1,h2,h3⟩ := ih b (by simp [hcb, ha])
    refine ⟨1 :: costs,e, ?_,h1,?_,?_⟩
    · have hne : a.stacks p.counter ≠ [] := by simp [ha]
      have ht := UnaryForPrograms.Visits.step hne (advance_eval p src _) hcb he
      convert ht using 1
      simp only [List.length_cons]
      omega
    · simpa [hsrc,List.drop_tail] using h2
    · intro j hc hs
      rw [h3 j hc hs]
      simp [b, advanced, hs, UnaryForPrograms.popped_other p a j hc]

def command (p : UnaryForPrograms.Ports R S) (src dst : Fin S) : Cmd R S :=
  .seq (UnaryForPrograms.forCmd p (advance p src))
    (.seq (.base (.atom (.peek src p.bit p.flag)))
      (.seq (.base (.atom (.push dst p.bit))) (CallWorkspace.clearOne src p.bit p.flag)))

/-- Arbitrary initial registers and stack suffixes are allowed. Only the
index, the data word and the output are touched. -/
theorem command_eval (p : UnaryForPrograms.Ports R S) (src dst : Fin S)
    (hcs : p.counter ≠ src) (hcd : p.counter ≠ dst) (hsd : src ≠ dst)
    (hregs : p.bit ≠ p.flag) (d : State R S) :
    ∃ t e, Eval (command p src dst) t d e ∧
      e.stacks = Function.update (Function.update (Function.update d.stacks p.counter []) src []) dst
        (((d.stacks src)[(d.stacks p.counter).length]?.getD false) :: d.stacks dst) ∧
      t ≤ 3 * (d.stacks p.counter).length + 2 * (d.stacks src).length + 7 := by
  obtain ⟨a, ha, hcount, hsrc, hframe⟩ := skip_eval p src hcs d
  let b : State R S := ⟨readRegs a.regs p.bit p.flag (a.stacks src).head?, a.stacks⟩
  have hpeek : Eval (.base (.atom (.peek src p.bit p.flag))) 1 a b := .base (.atom _ _)
  let c : State R S := ⟨b.regs, Function.update b.stacks dst (b.regs p.bit :: b.stacks dst)⟩
  have hpush : Eval (.base (.atom (.push dst p.bit))) 1 b c := .base (.atom _ _)
  have hbit : b.regs p.bit = (d.stacks src)[(d.stacks p.counter).length]?.getD false := by
    simp [b, readRegs_value _ _ _ _ hregs, hsrc]
  have hds : c.stacks src = (d.stacks src).drop (d.stacks p.counter).length := by
    simp [c,b, hsd,hsrc]
  refine ⟨_, _, ha.seq (hpeek.seq (hpush.seq (CallWorkspace.clearOne_eval src p.bit p.flag c))), ?_, ?_⟩
  · funext j
    by_cases jo : j = dst
    · subst j
      simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, hsd.symm, c, b,
        hframe dst hcd.symm hsd.symm, readRegs_value _ _ _ _ hregs, hsrc]
    by_cases js : j = src
    · subst j
      simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, jo]
    by_cases jc : j = p.counter
    · subst j
      simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, c, b, jo, js, hcount]
    · simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, c, b, jo, js, jc, hframe j jc js]
  · rw [hds, List.length_drop]
    omega

end Sudoku.Frontier.DigitWireLang.At
