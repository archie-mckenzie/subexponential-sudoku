import Sudoku.Offset.OffsetCode

/-! A fixed loop for an arbitrary compiled step. The current payload, next
word and copy scratch occupy separate stacks. Each iteration consumes the
guard bit, and both the time and the cleanup of all stacks are accounted for. -/
namespace Sudoku.Frontier.Offset
open DigitWireLang OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

namespace Loop
variable {f : Code} (c : Compiled f) {S : ℕ} (l : Layout 1 (4+c.slots) S)

private def ports : Layout 1 c.slots S where
  inputs _ := l.fresh 0
  dst := l.fresh 1
  work j := l.rest j le_rfl
  work_injective := l.rest_injective le_rfl
  work_ne_dst j := l.rest_ne_fresh j le_rfl 1
  work_ne_input j _ := l.rest_ne_fresh j le_rfl 0
  input_ne_dst _ := by simp

private def pop (i : Fin S) : Cmd 2 S := .base (.atom (.pop i 0 1))

private def step : Cmd 2 S :=
  .seq (c.command (ports c l))
  (.seq (Atoms.clear (l.fresh 0))
  (.seq (Atoms.copy (l.fresh 1) (l.fresh 0) (l.fresh 2))
    (Atoms.clear (l.fresh 1))))

private def body : Cmd 2 S := .seq (step c l) (pop (l.fresh 0))

def code : Cmd 2 S :=
  .seq (Atoms.copy (l.inputs 0) (l.fresh 0) (l.fresh 2))
  (.seq (pop (l.fresh 0))
  (.seq (.while 0 (body c l))
  (.seq (Atoms.copy (l.fresh 0) l.dst (l.fresh 2))
    (Atoms.clear (l.fresh 0)))))

private theorem pop_eval {i : Fin S} {flag : Bool} {x : Bits}
    (d : State 2 S) {env : Fin S → Bits}
    (ds : d.stacks = Function.update env i (flag :: x)) :
    ∃ e, Eval (pop i) 1 d e ∧ e.regs 0 = flag ∧ e.stacks = Function.update env i x := by
  refine ⟨_, .base (.atom (.pop i 0 1) d), ?_, ?_⟩
  · change (readRegs d.regs 0 1 (d.stacks i).head?) 0 = _
    rw [readRegs_value d.regs 0 1 _ (by decide),ds,Function.update_self]
    rfl
  · change Function.update d.stacks i (d.stacks i).tail = _
    simp [ds]

variable {env : Fin S → Bits} (hw : ∀ i, env (l.work i) = [])

include hw in
private theorem step_eval {x y : Bits} {n : ℕ} (run : Run f x y n)
    (d : State 2 S) (ds : d.stacks = Function.update env (l.fresh 0) x) :
    ∃ t e, Eval (step c l) t d e ∧ e.stacks = Function.update env (l.fresh 0) y ∧
      t ≤ n + 2*x.length + 9*y.length + 11 := by
  have empty1 : env (l.fresh 1) = [] := hw _
  have empty2 : env (l.fresh 2) = [] := hw _
  obtain ⟨t, a, ha, sa, ta⟩ := c.correct (ports c l) d run
    (by simp [ports, ds]) (fun j => by simp [ports, ds, show env (l.rest j le_rfl) = [] from hw _])
  change a.stacks = Function.update d.stacks (l.fresh 1) (y ++ d.stacks (l.fresh 1)) at sa
  simp [ds,empty1] at sa
  obtain ⟨b,hb,sb⟩ := Atoms.clear_eval (l.fresh 0) a
  obtain ⟨g,hg,sg⟩ := Atoms.copy_eval (l.fresh 1) (l.fresh 0) (l.fresh 2)
    (by simp) (by simp) (by simp) b (by simp [sb,sa,empty2])
  obtain ⟨e,he,se⟩ := Atoms.clear_eval (l.fresh 1) g
  refine ⟨_, e, ha.seq (hb.seq (hg.seq he)), ?_, ?_⟩
  · funext j
    by_cases h : j = l.fresh 1
    · subst j; simp [se,empty1]
    by_cases k : j = l.fresh 0
    · subst j; simp [se,sg,sb,sa]
    simp [se,sg,sb,sa,h,k]
  · simp only [sg,sb,sa]
    simp
    omega

include hw in
private theorem cycle_eval {w z : Bits} {n : ℕ} (run : Run (.loop f) w z n)
    (d : State 2 S) (ds : d.stacks = Function.update env (l.fresh 0) w) :
    ∃ t a e, Eval (pop (l.fresh 0)) 1 d a ∧ Eval (.while 0 (body c l)) t a e ∧
      e.stacks = Function.update env (l.fresh 0) z ∧
      7*w.length + 5 + (1 + (t + (9*z.length + 8))) ≤ n := by
  induction n using Nat.strong_induction_on generalizing w z d with
  | h n ih =>
    cases run with
    | @done x =>
      obtain ⟨a,hp,flag,sa⟩ := pop_eval d ds
      refine ⟨1,a,a,hp,.while_false flag,sa,?_⟩
      simp only [List.length_cons]
      omega
    | @more x y z _ a b first rest =>
      obtain ⟨s,hp,flag,ss⟩ := pop_eval d ds
      obtain ⟨t,g,hg,sg,tg⟩ := step_eval c l hw first s ss
      obtain ⟨u,v,e,hv,he,se,te⟩ := ih b (by omega) rest g sg
      refine ⟨_,s,e,hp,.while_true flag (hg.seq hv) he,se,?_⟩
      simp only [List.length_cons]
      omega

theorem correct (d : State 2 S) {x y : Bits} {n : ℕ} (run : Run (.loop f) x y n)
    (hin : d.stacks (l.inputs 0) = x) (clean : ∀ i, d.stacks (l.work i) = []) :
    ∃ t e, Eval (code c l) t d e ∧
      e.stacks = Function.update d.stacks l.dst (y ++ d.stacks l.dst) ∧ t ≤ n := by
  have zero : d.stacks (l.fresh 0) = [] := clean _
  have two : d.stacks (l.fresh 2) = [] := clean _
  obtain ⟨m,hm,sm⟩ := Atoms.copy_eval (l.inputs 0) (l.fresh 0) (l.fresh 2)
    (l.fresh_ne_input 0 0).symm (l.fresh_ne_input 2 0).symm (by simp) d two
  rw [hin,zero,List.append_nil] at sm
  obtain ⟨t,a,e,hp,he,se,te⟩ := cycle_eval c l clean run m sm
  obtain ⟨u,hu,su⟩ := Atoms.copy_eval (l.fresh 0) l.dst (l.fresh 2)
    (l.fresh_ne_dst 0) (by simp) (l.fresh_ne_dst 2) e (by simp [se,two])
  obtain ⟨g,hg,sg⟩ := Atoms.clear_eval (l.fresh 0) u
  refine ⟨_,g,hm.seq (hp.seq (he.seq (hu.seq hg))),?_,?_⟩
  · funext j
    by_cases h : j = l.fresh 0
    · subst j; simp [sg,zero]
    by_cases hd : j = l.dst
    · subst j; simp [sg,su,se,(l.fresh_ne_dst 0).symm]
    simp [sg,su,se,h,hd]
  · simp [hin,su,se]
    omega

end Loop

def compileLoop {f : Code} (c : Compiled f) : Compiled (.loop f) where
  slots := 4 + c.slots
  command := Loop.code c
  correct := Loop.correct c

end Sudoku.Frontier.Offset
