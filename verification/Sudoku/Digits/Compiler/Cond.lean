import Sudoku.Digits.Compiler.Kernel
import Sudoku.CallWorkspace

/-! The conditional computes its guard once. Both branches first erase
the guard's private tape and then execute the selected expression. -/
namespace Sudoku.Frontier.DigitWireLang

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

private def condCode {n S : ℕ} {c a b : Expr n} (K : Kernel c) (A : Kernel a) (B : Kernel b)
    (l : Layout n (4 + max c.slots (max a.slots b.slots)) S) : Cmd 2 S :=
  .seq (K.command (l.sub 0 (le_max_left ..)))
    (.seq (.base (.atom (.peek (l.fresh 0) 0 1)))
      (.ite 0
        (.seq (CallWorkspace.clearOne (l.fresh 0) 0 1)
          (A.command (l.keep ((le_max_left ..).trans (le_max_right ..)))))
        (.seq (CallWorkspace.clearOne (l.fresh 0) 0 1)
          (B.command (l.keep ((le_max_right ..).trans (le_max_right ..)))))))

private theorem cond_large (x : ℕ) : 5*x + 10 ≤ wrap x := by
  nlinarith only [wrap_large x, Nat.zero_le (x^2), Nat.zero_le x]

def condKernel {n : ℕ} {c a b : Expr n} (K : Kernel c) (A : Kernel a) (B : Kernel b) :
    Kernel (.ifHead c a b) where
  command := condCode K A B
  correct := by
    intro S l d bound hw hi
    change Layout n (4 + max c.slots (max a.slots b.slots)) S at l
    let v := fun i => d.stacks (l.inputs i)
    let w := c.eval v
    let guardLayout := l.sub (0 : Fin 4) (le_max_left c.slots (max a.slots b.slots))
    obtain ⟨t, g, gt, gs, tb⟩ := K.correct guardLayout d bound (fun j => hw _) hi
    have empty : d.stacks (l.fresh 0) = [] := hw _
    change g.stacks = Function.update d.stacks (l.fresh 0) (w ++ d.stacks (l.fresh 0)) at gs
    rw [empty, List.append_nil] at gs
    have hasWord : g.stacks (l.fresh 0) = w := by simp [gs]
    let atom : StructuredProgram.Atom 2 S := .peek (l.fresh 0) 0 1
    let h := atom.eval g
    have step : Eval (.base (.atom atom)) 1 g h := .base (.atom _ _)
    have hs : h.stacks = g.stacks := rfl
    have flag : h.regs 0 = w.headD false := by
      change (readRegs g.regs 0 1 (g.stacks (l.fresh 0)).head?) 0 = _
      rw [readRegs_value g.regs 0 1 _ (by decide), hasWord]
      cases w <;> rfl
    let f := CallWorkspace.clearedOne (l.fresh 0) 0 1 h
    have restored : f.stacks = d.stacks := by
      change Function.update h.stacks (l.fresh 0) [] = _
      rw [hs, gs]
      funext j
      by_cases he : j = l.fresh 0
      · subst j; simp [empty]
      · simp [he]
    have clear := CallWorkspace.clearOne_eval (l.fresh 0) (0 : Fin 2) 1 h
    change Eval _ _ h f at clear
    have wl : w.length ≤ c.budget bound := c.length_le_budget v bound hi
    have large : 5*(c.budget bound + a.budget bound + b.budget bound) + 10 ≤
        (Expr.ifHead c a b).budget bound := cond_large _
    cases flagWord : w.headD false
    · let lb := l.keep ((le_max_right a.slots b.slots).trans (le_max_right c.slots _))
      obtain ⟨u, e, he, es, ub⟩ := B.correct lb f bound
        (fun j => by rw [restored]; exact hw _) (fun j => by rw [restored]; exact hi j)
      refine ⟨_, e, gt.seq (step.seq (.ite_false (flag.trans flagWord) (clear.seq he))), ?_, ?_⟩
      · change e.stacks = Function.update d.stacks l.dst
          ((if w.headD false then a.eval v else b.eval v) ++ _)
        rw [flagWord]
        rw [restored] at es
        exact es
      · rw [hs, hasWord]
        omega
    · let la := l.keep ((le_max_left a.slots b.slots).trans (le_max_right c.slots _))
      obtain ⟨u, e, he, es, ub⟩ := A.correct la f bound
        (fun j => by rw [restored]; exact hw _) (fun j => by rw [restored]; exact hi j)
      refine ⟨_, e, gt.seq (step.seq (.ite_true (flag.trans flagWord) (clear.seq he))), ?_, ?_⟩
      · change e.stacks = Function.update d.stacks l.dst
          ((if w.headD false then a.eval v else b.eval v) ++ _)
        rw [flagWord]
        rw [restored] at es
        exact es
      · rw [hs, hasWord]
        omega

end Sudoku.Frontier.DigitWireLang
