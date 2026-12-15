import Sudoku.Offset.OffsetCode

/-! The guard is evaluated once and its storage is cleared before the branch. -/

namespace Sudoku.Frontier.Offset
open DigitWireLang OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

def compileTest {t f g : Code} (T : Compiled t) (F : Compiled f) (G : Compiled g) :
    Compiled (.test t f g) where
  slots := 4 + max T.slots (max F.slots G.slots)
  command l := .seq (T.command (l.sub 0 (le_max_left ..)))
    (.seq (.base (.atom (.peek (l.fresh 0) 0 1)))
      (.ite 0
        (.seq (Atoms.clear (l.fresh 0))
          (F.command (l.keep ((le_max_left ..).trans (le_max_right ..)))))
        (.seq (Atoms.clear (l.fresh 0))
          (G.command (l.keep ((le_max_right ..).trans (le_max_right ..)))))))
  correct := by
    intro S l d x z n run inp clean
    cases run with
    | @test _ w _ _ _ _ a b guard branch =>
      obtain ⟨s,d₁,h₁,w₁,b₁⟩ := T.correct (l.sub 0 (le_max_left ..)) d guard inp (fun _ => clean _)
      have emp : d.stacks (l.fresh 0) = [] := clean _
      change d₁.stacks = Function.update d.stacks (l.fresh 0) (w ++ d.stacks (l.fresh 0)) at w₁
      rw [emp,List.append_nil] at w₁
      have stored : d₁.stacks (l.fresh 0) = w := by simp [w₁]
      let peek : StructuredProgram.Atom 2 S := .peek (l.fresh 0) 0 1
      let d₂ := peek.eval d₁
      have h₂ : Eval (.base (.atom peek)) 1 d₁ d₂ := .base (.atom _ _)
      have w₂ : d₂.stacks = d₁.stacks := rfl
      have flag : d₂.regs 0 = w.headD false := by
        change (readRegs d₁.regs 0 1 (d₁.stacks (l.fresh 0)).head?) 0 = _
        rw [readRegs_value d₁.regs 0 1 _ (by decide),stored]
        cases w <;> rfl
      obtain ⟨d₃,h₃,w₃⟩ := Atoms.clear_eval (l.fresh 0) d₂
      have restored : d₃.stacks = d.stacks := by
        rw [w₃,w₂,w₁,Function.update_idem,← emp,Function.update_eq_self]
      cases test : w.headD false
      · rw [test,ite_eq_right (by decide : ¬ false = true)] at branch
        let L := l.keep ((le_max_right F.slots G.slots).trans (le_max_right T.slots _))
        obtain ⟨u,d₄,h₄,w₄,b₄⟩ := G.correct L d₃ branch (by rw [restored]; exact inp)
          (fun _ => by rw [restored]; exact clean _)
        rw [restored] at w₄
        refine ⟨_,d₄,h₁.seq (h₂.seq (.ite_false (flag.trans test) (h₃.seq h₄))),w₄,?_⟩
        rw [w₂,stored]
        omega
      · rw [test,ite_eq_left rfl] at branch
        let L := l.keep ((le_max_left F.slots G.slots).trans (le_max_right T.slots _))
        obtain ⟨u,d₄,h₄,w₄,b₄⟩ := F.correct L d₃ branch (by rw [restored]; exact inp)
          (fun _ => by rw [restored]; exact clean _)
        rw [restored] at w₄
        refine ⟨_,d₄,h₁.seq (h₂.seq (.ite_true (flag.trans test) (h₃.seq h₄))),w₄,?_⟩
        rw [w₂,stored]
        omega

end Sudoku.Frontier.Offset
