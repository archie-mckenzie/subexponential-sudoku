import Sudoku.Digits.Compiler.Kernel
import Sudoku.Digits.Compiler.Atoms
import Sudoku.Digits.Compiler.Unary

/-! Native composition, local binding, and word length for the bounded
word language. Binding computes its argument once, and clears the
temporary value after its last use. -/
namespace Sudoku.Frontier.DigitWireLang

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

variable {n : ℕ}

private def sizeCode {a : Expr n} (k : Kernel a) {S : ℕ}
    (l : Layout n (4+a.slots) S) : Cmd 2 S :=
  .seq (k.command (l.sub 0 le_rfl)) (Unary.command ⟨l.fresh 0, 0, 1⟩ l.dst)

def sizeKernel {a : Expr n} (k : Kernel a) : Kernel (.size a) where
  command := sizeCode k
  correct := by
    intro S l d B clean bounds
    change Layout n (4+a.slots) S at l
    let v := fun i => d.stacks (l.inputs i)
    obtain ⟨t,x,hx,hw,ht⟩ := k.correct (l.sub 0 le_rfl) d B (fun j => clean _) bounds
    have htmp : d.stacks (l.fresh 0) = [] := clean _
    change x.stacks = Function.update d.stacks (l.fresh 0) (a.eval v ++ d.stacks (l.fresh 0)) at hw
    rw [htmp, List.append_nil] at hw
    let p : UnaryForPrograms.Ports 2 S := ⟨l.fresh 0,0,1⟩
    obtain ⟨y, hy, hs⟩ := Unary.command_eval p l.dst (l.fresh_ne_dst 0) x
    have hi : x.stacks p.counter = a.eval v := by simp [hw,p]
    have hl := a.length_le_budget v B bounds
    refine ⟨_, y, hx.seq hy, ?_, ?_⟩
    · rw [hs, hi, hw]
      change Function.update (Function.update (Function.update d.stacks (l.fresh 0) _) (l.fresh 0) []) l.dst _ = _
      rw [Function.update_idem, ← htmp, Function.update_eq_self]
      simp [Expr.eval,v, (l.fresh_ne_dst 0).symm]
    · change t + (4*(x.stacks p.counter).length+2) ≤ wrap (a.budget B)
      rw [hi]
      nlinarith [wrap_large (a.budget B), Nat.zero_le ((a.budget B)^2)]

private def catCode {a b : Expr n} (k : Kernel a) (h : Kernel b) {S : ℕ}
    (l : Layout n (4+max a.slots b.slots) S) : Cmd 2 S :=
  .seq (h.command (l.keep (le_max_right ..))) (k.command (l.keep (le_max_left ..)))

def catKernel {a b : Expr n} (k : Kernel a) (h : Kernel b) : Kernel (.cat a b) where
  command := catCode k h
  correct := by
    intro S l d B clean bounds
    change Layout n (4+max a.slots b.slots) S at l
    let v := fun i => d.stacks (l.inputs i)
    obtain ⟨s,x,hx,hw,hs⟩ := h.correct (l.keep (le_max_right ..)) d B (fun _ => clean _) bounds
    change x.stacks = Function.update d.stacks l.dst (b.eval v ++ d.stacks l.dst) at hw
    have henv : (fun i => x.stacks (l.inputs i)) = v := by
      funext i; simp [hw,v,l.input_ne_dst]
    obtain ⟨t,y,hy,hw',ht⟩ := k.correct (l.keep (le_max_left ..)) x B
      (fun j => by
        change x.stacks (l.rest j (le_max_left ..)) = []
        rw [hw, Function.update_of_ne (l.rest_ne_dst _ _)]
        exact clean _)
      (fun i => by change (x.stacks (l.inputs i)).length ≤ B; simpa [hw,l.input_ne_dst] using bounds i)
    refine ⟨_,y,hx.seq hy,?_,?_⟩
    · change y.stacks = Function.update x.stacks l.dst (a.eval (fun i => x.stacks (l.inputs i)) ++ x.stacks l.dst) at hw'
      rw [henv] at hw'
      simp only [hw', hw, Function.update_self, Function.update_idem, List.append_assoc,
        Expr.eval, v]
    · change s + t ≤ wrap (a.budget B + b.budget B)
      rw [Nat.add_comm s t]
      exact (Nat.add_le_add ht hs).trans (le_wrap _)

private def letCode {a : Expr n} {b : Expr (n+1)} (k : Kernel a) (h : Kernel b) {S : ℕ}
    (l : Layout n (4+max a.slots b.slots) S) : Cmd 2 S :=
  .seq (k.command (l.sub 0 (le_max_left ..)))
    (.seq (h.command (l.bind 0 (le_max_right ..))) (Atoms.clear (l.fresh 0)))

def letKernel {a : Expr n} {b : Expr (n+1)} (k : Kernel a) (h : Kernel b) : Kernel (.letE a b) where
  command := letCode k h
  correct := by
    intro S l d B clean bounds
    change Layout n (4+max a.slots b.slots) S at l
    let v := fun i => d.stacks (l.inputs i)
    obtain ⟨t,x,hx,hw,ht⟩ := k.correct (l.sub 0 (le_max_left ..)) d B (fun _ => clean _) bounds
    have htmp : d.stacks (l.fresh 0) = [] := clean _
    change x.stacks = Function.update d.stacks (l.fresh 0) (a.eval v ++ d.stacks (l.fresh 0)) at hw
    rw [htmp,List.append_nil] at hw
    have hl := a.length_le_budget v B bounds
    let v' : Fin (n+1) → Word := Fin.cons (a.eval v) v
    have he : (fun i => x.stacks ((l.bind 0 (le_max_right a.slots b.slots)).inputs i)) = v' := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Layout.bind, v', hw]
      · simp [Layout.bind, v', v, hw, (l.fresh_ne_input 0 j).symm]
    obtain ⟨s,y,hy,hw',hs⟩ := h.correct (l.bind 0 (le_max_right ..)) x (B+a.budget B)
      (fun j => by
        change x.stacks (l.rest j (le_max_right ..)) = []
        rw [hw, Function.update_of_ne (l.rest_ne_fresh _ _ _)]
        exact clean _)
      (fun i => by
        change ((fun i => x.stacks ((l.bind 0 (le_max_right a.slots b.slots)).inputs i)) i).length ≤ _
        rw [he]
        refine Fin.cases (by simpa [v'] using hl.trans (Nat.le_add_left _ _)) (fun j => ?_) i
        simpa [v',v] using (bounds j).trans (Nat.le_add_right B (a.budget B)))
    rw [he] at hw'
    change y.stacks = Function.update x.stacks l.dst (b.eval v' ++ x.stacks l.dst) at hw'
    obtain ⟨z,hz,hw''⟩ := Atoms.clear_eval (l.fresh 0) y
    have hyw : y.stacks (l.fresh 0) = a.eval v := by simp [hw',hw]
    refine ⟨_,z,hx.seq (hy.seq hz),?_,?_⟩
    · rw [hw'', hw', hw]
      funext i
      by_cases hi : i = l.fresh 0
      · subst i; simp [htmp]
      · by_cases ho : i = l.dst
        · subst i; simp [hi, Expr.eval,v',v]
        · simp [hi,ho]
    · change t + (s + (2 * (y.stacks (l.fresh 0)).length + 3)) ≤ wrap (a.budget B + b.budget (B+a.budget B))
      rw [hyw]
      nlinarith [wrap_large (a.budget B + b.budget (B+a.budget B)),
        Nat.zero_le ((a.budget B+b.budget (B+a.budget B))^2)]

end Sudoku.Frontier.DigitWireLang
