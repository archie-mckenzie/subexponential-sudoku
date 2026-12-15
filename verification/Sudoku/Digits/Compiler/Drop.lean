import Sudoku.Digits.Compiler.Kernel
import Sudoku.RecoveryProgramStack

/-! Removing the first bit of a computed word also handles an empty word.
Two destructive transfers prepend its remaining suffix and clear scratch. -/
namespace Sudoku.Frontier.DigitWireLang

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open RecoveryProgramStack (transfer transferState transfer_eval)

private def dropCode {n S : ℕ} {x : Expr n} (K : Kernel x)
    (l : Layout n (Expr.drop x).slots S) : Cmd 2 S :=
  .seq (K.command (l.sub 0 le_rfl))
    (.seq (.base (.atom (.pop (l.fresh 0) 0 1)))
    (.seq (transfer (l.fresh 0) (l.fresh 1) 0 1) (transfer (l.fresh 1) l.dst 0 1)))

def dropKernel {n : ℕ} {x : Expr n} (K : Kernel x) : Kernel (.drop x) where
  command := dropCode K
  correct := by
    intro S l d B hw hi
    let v := fun i => d.stacks (l.inputs i)
    let w := x.eval v
    let sub := l.sub (0 : Fin 4) (le_rfl : x.slots ≤ x.slots)
    obtain ⟨t,g,ht,hg,hb⟩ := K.correct sub d B (fun j => hw _) hi
    have emp0 : d.stacks (l.fresh 0) = [] := hw _
    have emp1 : d.stacks (l.fresh 1) = [] := hw _
    have distinct : l.fresh 0 ≠ l.fresh 1 := fun h => (by decide : (0:Fin 4) ≠ 1) (l.fresh_injective h)
    have d0 := l.fresh_ne_dst 0
    have d1 := l.fresh_ne_dst 1
    change g.stacks = Function.update d.stacks (l.fresh 0) (w ++ d.stacks (l.fresh 0)) at hg
    rw [emp0, List.append_nil] at hg
    let atom : StructuredProgram.Atom 2 S := .pop (l.fresh 0) 0 1
    let a := atom.eval g
    have ha : Eval (.base (.atom atom)) 1 g a := .base (.atom _ _)
    have hs : a.stacks = Function.update g.stacks (l.fresh 0) w.tail := by
      change Function.update g.stacks (l.fresh 0) (g.stacks (l.fresh 0)).tail = _
      rw [hg]
      simp
    have a0 : a.stacks (l.fresh 0) = w.tail := by simp [hs]
    have a1 : a.stacks (l.fresh 1) = [] := by simp [hs,hg,distinct.symm,emp1]
    let b := transferState (l.fresh 0) (l.fresh 1) 0 1 a
    let f := transferState (l.fresh 1) l.dst 0 1 b
    have h1 := transfer_eval (l.fresh 0) (l.fresh 1) (0:Fin 2) 1 distinct (by decide) a
    have h2 := transfer_eval (l.fresh 1) l.dst (0:Fin 2) 1 d1 (by decide) b
    have b1 : b.stacks (l.fresh 1) = w.tail.reverse := by
      simp [b,transferState,StackRoutines.transferStacks,a1,a0]
    refine ⟨_, f, ht.seq (ha.seq (h1.seq h2)), ?_, ?_⟩
    · change f.stacks = Function.update d.stacks l.dst (w.tail ++ d.stacks l.dst)
      funext j
      by_cases jd : j = l.dst
      · subst j
        simp [f,b,transferState,StackRoutines.transferStacks,hs,hg,
          d0.symm,d1.symm,distinct.symm,emp1]
      by_cases js : j = l.fresh 0
      · subst j
        simp [f,b,transferState,StackRoutines.transferStacks,distinct,d0,emp0]
      by_cases jt : j = l.fresh 1
      · subst j
        simp [f,transferState,StackRoutines.transferStacks,d1,emp1]
      · simp [f,b,transferState,StackRoutines.transferStacks,hs,hg,jd,js,jt]
    · rw [a0, b1, List.length_reverse, List.length_tail]
      have hlen : w.length ≤ x.budget B := x.length_le_budget v B hi
      change _ ≤ wrap (x.budget B)
      have huge := wrap_large (x.budget B)
      have h : 10 * x.budget B + 10 ≤ wrap (x.budget B) := by
        nlinarith only [huge, Nat.zero_le ((x.budget B)^2), Nat.zero_le (x.budget B)]
      omega

end Sudoku.Frontier.DigitWireLang
