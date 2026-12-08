import Sudoku.Digits.Compiler.Kernel
import Sudoku.Digits.Compiler.Tab
import Sudoku.Digits.Compiler.Unary

/-! Compilation of a bounded comprehension. Its bound and unary index occupy
two distinct scratch stacks. The body reuses its assigned workspace, and
sees the same values in all its other input ports on every visit. -/
namespace Sudoku.Frontier.DigitWireLang

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

namespace Tab

private def ports {S : ℕ} (i : Fin S) : UnaryForPrograms.Ports 2 S := ⟨i, 0, 1⟩

private def run {S : ℕ} (raw idx : Fin S) (bound body : Cmd 2 S) : Cmd 2 S :=
  .seq bound (.seq (Unary.command (ports raw) idx) (UnaryForPrograms.forCmd (ports idx) body))

private theorem run_eval {S : ℕ} (raw idx out : Fin S)
    (hri : raw ≠ idx) (hoi : out ≠ idx) (bound body : Cmd 2 S)
    (d : State 2 S) (hraw : d.stacks raw = []) (hidx : d.stacks idx = [])
    (word : Word) (value : ℕ → Word) (A T : ℕ)
    (hA : ∃ t a, Eval bound t d a ∧ a.stacks = Function.update d.stacks raw word ∧ t ≤ A)
    (hT : Body (ports idx) out body d value word.length T) :
    ∃ t e, Eval (run raw idx bound body) t d e ∧
      e.stacks = Function.update d.stacks out
        ((List.range word.length).flatMap value ++ d.stacks out) ∧
      t ≤ A + (4*word.length+2) + (word.length*(T+2)+2) := by
  obtain ⟨ta, a, ha, has, hta⟩ := hA
  obtain ⟨b, hb, hbs⟩ := Unary.command_eval (ports raw) idx hri a
  change Eval (Unary.command (ports raw) idx) (4 * (a.stacks raw).length + 2) a b at hb
  rw [has, Function.update_self] at hb
  have hbs' : b.stacks = Function.update d.stacks idx (List.replicate word.length true) := by
    funext j
    by_cases hj : j = idx
    · subst j
      simp [hbs, ports, has, hri.symm, hidx]
    · by_cases hr : j = raw
      · subst j
        simp [hbs, ports, hj, hraw]
      · simp [hbs, ports, hj, hr, has]
  have spec : Body (ports idx) out body b value word.length T := by
    intro i hi x hf hc
    refine hT i hi x (fun j hj ho => (hf j hj ho).trans ?_) hc
    change j ≠ idx at hj
    simp [hbs', hj]
  obtain ⟨tl, e, hl, hes, htl⟩ := eval (ports idx) out hoi body b value word.length T
    (by simp [ports, hbs']) spec
  refine ⟨ta+((4*word.length+2)+tl), e, ha.seq (hb.seq hl), ?_, by omega⟩
  funext j
  by_cases ho : j = out
  · subst j
    simp [hes, ports, hbs', hoi]
  · by_cases hj : j = idx
    · subst j
      simp [hes, ports, ho, hidx]
    · simp [hes, ports, ho, hj, hbs']

end Tab

/-- Compile variable-length tabulation into fixed control with a paid
normalization and one actual body evaluation per index. -/
def tabKernel {n : ℕ} {a : Expr n} {f : Expr (n+1)} (K : Kernel a) (H : Kernel f) :
    Kernel (.tab a f) where
  command l := Tab.run (l.fresh 0) (l.fresh 1)
    (K.command (l.sub 0 (le_max_left ..))) (H.command (l.bind 1 (le_max_right ..)))
  correct := by
    intro S l d B hwork hin
    let L : Layout n (4 + max a.slots f.slots) S := l
    let u := L.sub 0 (le_max_left a.slots f.slots)
    let v := L.bind 1 (le_max_right a.slots f.slots)
    let env := fun j => d.stacks (L.inputs j)
    let w := a.eval env
    let value := fun i => f.eval (Fin.cons (List.replicate i true) env)
    let A := a.budget B
    let T := f.budget (B+A)
    have hlen : w.length ≤ A := a.length_le_budget env B hin
    have hr : d.stacks (L.fresh 0) = [] := hwork _
    have hi : d.stacks (L.fresh 1) = [] := hwork _
    obtain ⟨ta, sa, hta, hsa, hta'⟩ := K.correct u d B (fun j => hwork _) hin
    have hsa' : sa.stacks = Function.update d.stacks (L.fresh 0) w := by
      change sa.stacks = Function.update d.stacks (L.fresh 0) (w ++ d.stacks (L.fresh 0)) at hsa
      simpa [hr] using hsa
    have hbody : Tab.Body (Tab.ports (L.fresh 1)) L.dst (H.command v) d value w.length T := by
      intro i hwi b hf hc
      have herr (j : Fin f.slots) : b.stacks (v.work j) = [] := by
        have hj : f.slots ≤ max a.slots f.slots := le_max_right ..
        exact (hf (L.rest j hj) (L.rest_ne_fresh j hj 1) (L.rest_ne_dst j hj)).trans (hwork _)
      have henv : (fun j => b.stacks (v.inputs j)) = Fin.cons (List.replicate i true) env := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact hc
        · change b.stacks (L.inputs j) = d.stacks (L.inputs j)
          exact hf _ (L.fresh_ne_input 1 j).symm (L.input_ne_dst j)
      have hbi : ∀ j, (b.stacks (v.inputs j)).length ≤ B+A := by
        intro j
        change ((fun j => b.stacks (v.inputs j)) j).length ≤ B+A
        rw [henv]
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using (by omega : i ≤ B+A)
        · simpa using (hin j).trans (Nat.le_add_right B A)
      obtain ⟨tb, c, htb, hcs, htb'⟩ := H.correct v b (B+A) herr hbi
      rw [henv] at hcs
      exact ⟨tb,c,htb,hcs,htb'⟩
    have hri : L.fresh 0 ≠ L.fresh 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (L.fresh_injective h)
    obtain ⟨t,e,ht,hes,ht'⟩ := Tab.run_eval (L.fresh 0) (L.fresh 1) L.dst hri
      (L.fresh_ne_dst 1).symm (K.command u) (H.command v) d hr hi w value A T
      ⟨ta, sa, hta, hsa', hta'⟩ hbody
    refine ⟨t,e,ht,hes,ht'.trans ?_⟩
    change _ ≤ wrap (A+T)
    have hprod := Nat.mul_le_mul_right (T+2) hlen
    have hwrap := wrap_large (A+T)
    nlinarith only [hprod, hlen, hwrap, Nat.zero_le (A*T), Nat.zero_le (A^2), Nat.zero_le (T^2),
      Nat.zero_le T, Nat.zero_le A]

end Sudoku.Frontier.DigitWireLang
