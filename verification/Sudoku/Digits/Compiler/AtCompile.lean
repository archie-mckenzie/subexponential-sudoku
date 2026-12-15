import Sudoku.Digits.Compiler.At
import Sudoku.Digits.Compiler.Kernel

namespace Sudoku.Frontier.DigitWireLang

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

private def indexPorts {S : ℕ} (idx : Fin S) : UnaryForPrograms.Ports 2 S :=
  ⟨idx, 0, 1⟩

private def atCode {n S : ℕ} {a i : Expr n} (K : Kernel a) (H : Kernel i)
    (l : Layout n (4 + max a.slots i.slots) S) : Cmd 2 S :=
  .seq (K.command (l.sub 0 (le_max_left ..)))
    (.seq (H.command (l.sub 1 (le_max_right ..)))
      (At.command (indexPorts (l.fresh 1)) (l.fresh 0) l.dst))

def atKernel {n : ℕ} {a i : Expr n} (K : Kernel a) (H : Kernel i) : Kernel (.atBit a i) where
  command l := atCode K H l
  correct := by
    intro S l d B hclean hinputs
    change Layout n (4 + max a.slots i.slots) S at l
    let v := fun j => d.stacks (l.inputs j)
    have hzero (j : Fin 4) : d.stacks (l.fresh j) = [] := hclean _
    have hne : l.fresh 1 ≠ l.fresh 0 := by simp
    obtain ⟨t, m, ht, hm, bt⟩ := K.correct (l.sub 0 (le_max_left ..)) d B
      (fun _ => hclean _) hinputs
    have hm' : m.stacks = Function.update d.stacks (l.fresh 0) (a.eval v) := by
      simpa only [Layout.sub, hzero, List.append_nil, v] using hm
    have hmIn (j : Fin n) : m.stacks (l.inputs j) = v j := by
      rw [hm', Function.update_of_ne (l.fresh_ne_input 0 j).symm]
    have hmRest (j : Fin i.slots) :
        m.stacks ((l.sub 1 (le_max_right a.slots i.slots)).work j) = [] := by
      change m.stacks (l.rest j (le_max_right a.slots i.slots)) = []
      rw [hm', Function.update_of_ne (l.rest_ne_fresh j (le_max_right a.slots i.slots) 0)]
      exact hclean _
    obtain ⟨u, q, hu, hq, bu⟩ := H.correct (l.sub 1 (le_max_right ..)) m B hmRest
      (fun j => by change (m.stacks (l.inputs j)).length ≤ B; rw [hmIn]; exact hinputs j)
    have hq' : q.stacks = Function.update m.stacks (l.fresh 1) (i.eval v) := by
      have h1 : m.stacks (l.fresh 1) = [] := by rw [hm', Function.update_of_ne hne, hzero]
      simpa only [Layout.sub, hmIn, h1, List.append_nil] using hq
    have qsrc : q.stacks (l.fresh 0) = a.eval v := by
      rw [hq', Function.update_of_ne hne.symm, hm', Function.update_self]
    have qidx : q.stacks (l.fresh 1) = i.eval v := by rw [hq', Function.update_self]
    have qdst : q.stacks l.dst = d.stacks l.dst := by
      rw [hq', Function.update_of_ne (l.fresh_ne_dst 1).symm, hm',
        Function.update_of_ne (l.fresh_ne_dst 0).symm]
    obtain ⟨w, f, hw, hf, bw⟩ := At.command_eval (indexPorts (l.fresh 1)) (l.fresh 0) l.dst
      hne (l.fresh_ne_dst 1) (l.fresh_ne_dst 0) (by decide : (0 : Fin 2) ≠ 1) q
    refine ⟨_, f, ht.seq (hu.seq hw), ?_, ?_⟩
    · simp only [indexPorts, qsrc, qidx, qdst, Expr.eval, List.singleton_append] at hf ⊢
      rw [hf]
      funext j
      by_cases ho : j = l.dst
      · subst j; simp [v]
      rw [Function.update_of_ne ho, Function.update_of_ne ho]
      by_cases hs : j = l.fresh 0
      · subst j; simp [hzero]
      rw [Function.update_of_ne hs]
      by_cases hi : j = l.fresh 1
      · subst j; simp [hzero]
      rw [Function.update_of_ne hi, hq', Function.update_of_ne hi, hm', Function.update_of_ne hs]
    · change t + (u+w) ≤ wrap (a.budget B + i.budget B)
      simp only [indexPorts, qsrc, qidx] at bw
      have la := a.length_le_budget v B hinputs
      have li := i.length_le_budget v B hinputs
      have big := wrap_large (a.budget B + i.budget B)
      have lin : a.budget B + i.budget B + 2 ≤ (a.budget B + i.budget B + 2)^2 :=
        Nat.le_self_pow (by decide) _
      omega

end Sudoku.Frontier.DigitWireLang
