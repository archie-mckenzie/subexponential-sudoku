import Sudoku.Offset.OffsetCode

/-! Uniform compilation of finite expressions and non-iterating combinators.
Input stacks are read-only. All temporary storage is cleared on every path. -/

namespace Sudoku.Frontier.Offset
open DigitWireLang OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

def compileAtom (e : Expr 1) : Compiled (.atom e) where
  slots := e.slots
  command := e.kernel.command
  correct := by
    intro S l d x y n run inp clean
    cases run
    have he : (fun i => d.stacks (l.inputs i)) = fun _ => x := by
      funext i
      rw [Subsingleton.elim i 0, inp]
    obtain ⟨t,f,ht,hf,hb⟩ := e.kernel.correct l d x.length clean (fun i => by
      change ((fun j => d.stacks (l.inputs j)) i).length ≤ _
      rw [he])
    rw [he] at hf
    exact ⟨t,f,ht,hf,hb⟩

variable {f g t : Code}

def compileCat (F : Compiled f) (G : Compiled g) : Compiled (.cat f g) where
  slots := 4 + max F.slots G.slots
  command l := .seq (G.command (l.keep (le_max_right ..)))
    (F.command (l.keep (le_max_left ..)))
  correct := by
    intro S l d x yz n run inp clean
    cases run with
    | @cat _ y z _ _ a b fy gz =>
      obtain ⟨s,d₁,h₁,w₁,b₁⟩ := G.correct (l.keep (le_max_right ..)) d gz inp (fun _ => clean _)
      change d₁.stacks = Function.update d.stacks l.dst (z ++ d.stacks l.dst) at w₁
      obtain ⟨u,d₂,h₂,w₂,b₂⟩ := F.correct (l.keep (le_max_left ..)) d₁ fy
        (by change d₁.stacks (l.inputs 0) = x
            rw [w₁,Function.update_of_ne (l.input_ne_dst _),inp])
        (fun j => by
          change d₁.stacks (l.rest j (le_max_left ..)) = []
          rw [w₁,Function.update_of_ne (l.rest_ne_dst _ _)]
          exact clean _)
      change d₂.stacks = Function.update d₁.stacks l.dst (y ++ d₁.stacks l.dst) at w₂
      refine ⟨_,d₂,h₁.seq h₂,?_,by omega⟩
      simp only [w₂,w₁,Function.update_self,Function.update_idem,List.append_assoc]

/-- The continuation reads just the value produced by the first program. -/
private def nextLayout {S a b : ℕ} (l : Layout 1 (4+max a b) S) : Layout 1 b S where
  inputs _ := l.fresh 0
  dst := l.dst
  work j := l.rest j (le_max_right ..)
  work_injective := l.rest_injective _
  work_ne_dst j := l.rest_ne_dst j _
  work_ne_input j _ := l.rest_ne_fresh j _ 0
  input_ne_dst _ := l.fresh_ne_dst 0

def compileComp (F : Compiled f) (G : Compiled g) : Compiled (.comp f g) where
  slots := 4 + max F.slots G.slots
  command l := .seq (F.command (l.sub 0 (le_max_left ..)))
    (.seq (G.command (nextLayout l)) (Atoms.clear (l.fresh 0)))
  correct := by
    intro S l d x z n run inp clean
    cases run with
    | @comp _ y _ _ _ a b fy gz =>
      obtain ⟨s,d₁,h₁,w₁,b₁⟩ := F.correct (l.sub 0 (le_max_left ..)) d fy inp (fun _ => clean _)
      have emp : d.stacks (l.fresh 0) = [] := clean _
      change d₁.stacks = Function.update d.stacks (l.fresh 0) (y ++ d.stacks (l.fresh 0)) at w₁
      rw [emp,List.append_nil] at w₁
      obtain ⟨u,d₂,h₂,w₂,b₂⟩ := G.correct (nextLayout l) d₁ gz
        (by change d₁.stacks (l.fresh 0) = y; simp [w₁])
        (fun j => by
          change d₁.stacks (l.rest j (le_max_right ..)) = []
          rw [w₁, Function.update_of_ne (l.rest_ne_fresh _ _ _)]
          exact clean _)
      change d₂.stacks = Function.update d₁.stacks l.dst (z ++ d₁.stacks l.dst) at w₂
      obtain ⟨d₃,h₃,w₃⟩ := Atoms.clear_eval (l.fresh 0) d₂
      have saved : d₂.stacks (l.fresh 0) = y := by simp [w₂,w₁]
      refine ⟨_,d₃,h₁.seq (h₂.seq h₃),?_,?_⟩
      · rw [w₃,w₂,w₁]
        funext i
        by_cases hi : i = l.fresh 0
        · subst i; simp [emp]
        · by_cases hd : i = l.dst
          · subst i; simp [hi]
          · simp [hi,hd]
      · rw [saved]
        omega

end Sudoku.Frontier.Offset
