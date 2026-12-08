import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import OAI.Algorithms.SubexponentialSAT.StackRoutines
import OAI.Algorithms.SubexponentialSAT.StructuredCalls
import Sudoku.GreedyContainers

/-!
A fixed finite program performs the accepted/rejected update at a runtime
unary index. It visits only the prefix through the selected bit, and restores
the index and all three mask orders. Every Boolean operation and stack
transition is included in the trace.
-/

namespace Sudoku.GreedyQueryUpdateProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

/-- Stacks: index, accepted, rejected, target, and four saved prefixes.
The head of each mask is coordinate zero. -/
def program : Program 5 8 31 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code := ![.pop 0 4 3 1, .branch 3 2 9, .push 7 4 3,
    .pop 1 0 3 4, .push 4 0 5, .pop 2 1 3 6, .push 5 1 7,
    .pop 3 2 3 8, .push 6 2 0,
    .pop 1 0 3 10, .pop 2 1 3 11, .pop 3 2 3 12,
    .bor 0 0 2 13, .bnot 4 2 14, .bor 1 1 4 15,
    .push 1 0 16, .push 2 1 17, .push 3 2 18,
    .pop 4 4 3 19, .branch 3 20 21, .push 1 4 18,
    .pop 5 4 3 22, .branch 3 23 24, .push 2 4 21,
    .pop 6 4 3 25, .branch 3 26 27, .push 3 4 24,
    .pop 7 4 3 28, .branch 3 29 30, .push 0 4 27, .halt]

def cfg (pc : Fin 31) (regs : Fin 5 → Bool)
    (q a r t ap rp tp qp : List Bool) : Cfg 5 8 31 :=
  ⟨some pc, regs, ![q, a, r, t, ap, rp, tp, qp]⟩

theorem skip_one (regs : Fin 5 → Bool) (qb ab rb tb : Bool)
    (q a r t ap rp tp qp : List Bool) :
    Trace program 9
      (cfg 0 regs (qb :: q) (ab :: a) (rb :: r) (tb :: t) ap rp tp qp)
      (cfg 0 ![ab, rb, tb, true, qb] q a r t
        (ab :: ap) (rb :: rp) (tb :: tp) (qb :: qp)) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs]
  congr 2
  constructor
  · funext i
    fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp

theorem skip_exit (regs : Fin 5 → Bool) (a r t ap rp tp qp : List Bool) :
    Trace program 2 (cfg 0 regs [] a r t ap rp tp qp)
      (cfg 9 (readRegs regs 4 3 none) [] a r t ap rp tp qp) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs]

theorem skip_prefix (q pa pr pt a r t ap rp tp qp : List Bool)
    (regs : Fin 5 → Bool) (ha : pa.length = q.length)
    (hr : pr.length = q.length) (ht : pt.length = q.length) :
    ∃ e : Fin 5 → Bool,
      Trace program (9 * q.length + 2)
        (cfg 0 regs q (pa ++ a) (pr ++ r) (pt ++ t) ap rp tp qp)
        (cfg 9 e [] a r t (pa.reverse ++ ap) (pr.reverse ++ rp)
          (pt.reverse ++ tp) (q.reverse ++ qp)) := by
  induction q generalizing pa pr pt regs ap rp tp qp with
  | nil =>
    have hae : pa = [] := List.length_eq_zero_iff.mp ha
    have hre : pr = [] := List.length_eq_zero_iff.mp hr
    have hte : pt = [] := List.length_eq_zero_iff.mp ht
    subst pa; subst pr; subst pt
    exact ⟨_, skip_exit regs a r t ap rp tp qp⟩
  | cons qb q ih =>
    cases pa with
    | nil => simp at ha
    | cons ab pa =>
      cases pr with
      | nil => simp at hr
      | cons rb pr =>
        cases pt with
        | nil => simp at ht
        | cons tb pt =>
          obtain ⟨e, he⟩ := ih (pa := pa) (pr := pr) (pt := pt)
            (regs := ![ab, rb, tb, true, qb]) (ap := ab :: ap)
            (rp := rb :: rp) (tp := tb :: tp) (qp := qb :: qp)
            (by simpa using ha) (by simpa using hr) (by simpa using ht)
          refine ⟨e, ?_⟩
          have h := (skip_one regs qb ab rb tb q (pa ++ a) (pr ++ r)
            (pt ++ t) ap rp tp qp).trans he
          simpa [List.reverse_cons, List.append_assoc, List.length_cons,
            Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem update_selected (regs : Fin 5 → Bool) (ab rb tb : Bool)
    (a r t ap rp tp qp : List Bool) :
    Trace program 9
      (cfg 9 regs [] (ab :: a) (rb :: r) (tb :: t) ap rp tp qp)
      (cfg 18 ![ab || tb, rb || !tb, tb, true, !tb] []
        ((ab || tb) :: a) ((rb || !tb) :: r) (tb :: t) ap rp tp qp) := by
  apply Computation.Trace.of_iterate
  norm_num [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs]
  congr 2
  constructor
  · funext i
    fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp

theorem restore_prefix (regs : Fin 5 → Bool)
    (a r t ap rp tp qp : List Bool) :
    Trace program (3 * (ap.length + rp.length + tp.length + qp.length) + 8)
      (cfg 18 regs [] a r t ap rp tp qp)
      (cfg 30 (readRegs regs 4 3 none) qp.reverse
        (ap.reverse ++ a) (rp.reverse ++ r) (tp.reverse ++ t) [] [] [] []) := by
  have h₁ := StackRoutines.transfer_trace program 4 1 4 3 18 19 20 21
    (by decide) (by decide) rfl rfl rfl regs ![[], a, r, t, ap, rp, tp, qp]
  have h₂ := StackRoutines.transfer_trace program 5 2 4 3 21 22 23 24
    (by decide) (by decide) rfl rfl rfl (readRegs regs 4 3 none)
    ![[], ap.reverse ++ a, r, t, [], rp, tp, qp]
  have h₃ := StackRoutines.transfer_trace program 6 3 4 3 24 25 26 27
    (by decide) (by decide) rfl rfl rfl (readRegs regs 4 3 none)
    ![[], ap.reverse ++ a, rp.reverse ++ r, t, [], [], tp, qp]
  have h₄ := StackRoutines.transfer_trace program 7 0 4 3 27 28 29 30
    (by decide) (by decide) rfl rfl rfl (readRegs regs 4 3 none)
    ![[], ap.reverse ++ a, rp.reverse ++ r, tp.reverse ++ t, [], [], [], qp]
  simp only [StackRoutines.transferResult] at h₁ h₂ h₃ h₄
  have e₁ : StackRoutines.transferStacks (4 : Fin 8) 1 ![[], a, r, t, ap, rp, tp, qp] =
      ![[], ap.reverse ++ a, r, t, [], rp, tp, qp] := by
    funext i; fin_cases i <;> simp [StackRoutines.transferStacks]
  have e₂ : StackRoutines.transferStacks (5 : Fin 8) 2
      ![[], ap.reverse ++ a, r, t, [], rp, tp, qp] =
      ![[], ap.reverse ++ a, rp.reverse ++ r, t, [], [], tp, qp] := by
    funext i; fin_cases i <;> simp [StackRoutines.transferStacks]
  have e₃ : StackRoutines.transferStacks (6 : Fin 8) 3
      ![[], ap.reverse ++ a, rp.reverse ++ r, t, [], [], tp, qp] =
      ![[], ap.reverse ++ a, rp.reverse ++ r, tp.reverse ++ t, [], [], [], qp] := by
    funext i; fin_cases i <;> simp [StackRoutines.transferStacks]
  have e₄ : StackRoutines.transferStacks (7 : Fin 8) 0
      ![[], ap.reverse ++ a, rp.reverse ++ r, tp.reverse ++ t, [], [], [], qp] =
      ![qp.reverse, ap.reverse ++ a, rp.reverse ++ r, tp.reverse ++ t, [], [], [], []] := by
    funext i; fin_cases i <;> simp [StackRoutines.transferStacks]
  rw [e₁] at h₁
  rw [e₂, StackRoutines.readRegs_reset] at h₂
  rw [e₃, StackRoutines.readRegs_reset] at h₃
  rw [e₄, StackRoutines.readRegs_reset] at h₄
  have h := h₁.trans (h₂.trans (h₃.trans h₄))
  convert h using 1 <;> simp [cfg, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] <;> omega

/-- The runtime index is preserved exactly, even if its unary word uses
arbitrary Boolean symbols. Scratch prefixes are empty again at return. -/
theorem update_trace (q pa pr pt a r t : List Bool) (ab rb tb : Bool)
    (regs : Fin 5 → Bool) (ha : pa.length = q.length)
    (hr : pr.length = q.length) (ht : pt.length = q.length) :
    ∃ e : Fin 5 → Bool,
      Trace program (21 * q.length + 20)
        (cfg 0 regs q (pa ++ ab :: a) (pr ++ rb :: r) (pt ++ tb :: t) [] [] [] [])
        ⟨none, e, ![q, pa ++ (ab || tb) :: a, pr ++ (rb || !tb) :: r,
          pt ++ tb :: t, [], [], [], []]⟩ := by
  obtain ⟨e, hskip⟩ := skip_prefix q pa pr pt (ab :: a) (rb :: r) (tb :: t)
    [] [] [] [] regs ha hr ht
  simp only [List.append_nil] at hskip
  have hupdate := update_selected e ab rb tb a r t pa.reverse pr.reverse pt.reverse q.reverse
  have hrestore := restore_prefix ![ab || tb, rb || !tb, tb, true, !tb]
    ((ab || tb) :: a) ((rb || !tb) :: r) (tb :: t)
    pa.reverse pr.reverse pt.reverse q.reverse
  simp only [List.reverse_reverse, List.length_reverse] at hrestore
  have hhalt : Trace program 1
      (cfg 30 (readRegs ![ab || tb, rb || !tb, tb, true, !tb] 4 3 none)
        q (pa ++ (ab || tb) :: a) (pr ++ (rb || !tb) :: r) (pt ++ tb :: t) [] [] [] [])
      ⟨none, readRegs ![ab || tb, rb || !tb, tb, true, !tb] 4 3 none,
        ![q, pa ++ (ab || tb) :: a, pr ++ (rb || !tb) :: r, pt ++ tb :: t, [], [], [], []]⟩ :=
    .cons rfl (.refl _)
  refine ⟨readRegs ![ab || tb, rb || !tb, tb, true, !tb] 4 3 none, ?_⟩
  have h := hskip.trans (hupdate.trans (hrestore.trans hhalt))
  convert h using 1 <;> omega

/-- A reusable source-level call: the caller may lift these fixed ports into
its own fixed register/stack layout with the standard linking theorem. -/
theorem update_eval (q pa pr pt a r t : List Bool) (ab rb tb : Bool)
    (regs : Fin 5 → Bool) (ha : pa.length = q.length)
    (hr : pr.length = q.length) (ht : pt.length = q.length) :
    ∃ e : Fin 5 → Bool,
      StructuredCalls.Eval (.call program) (21 * q.length + 20)
        ⟨regs, ![q, pa ++ ab :: a, pr ++ rb :: r, pt ++ tb :: t, [], [], [], []]⟩
        ⟨e, ![q, pa ++ (ab || tb) :: a, pr ++ (rb || !tb) :: r,
          pt ++ tb :: t, [], [], [], []]⟩ := by
  obtain ⟨e, h⟩ := update_trace q pa pr pt a r t ab rb tb regs ha hr ht
  exact ⟨e, StructuredCalls.Eval.call program h⟩

/-- The same update executes on the existing primitive tape machine, with
one fixed compiler overhead independent of every runtime mask and index. -/
theorem update_primitive (q pa pr pt a r t : List Bool) (ab rb tb : Bool)
    (regs : Fin 5 → Bool) (ha : pa.length = q.length)
    (hr : pr.length = q.length) (ht : pt.length = q.length) :
    ∃ e : Fin 5 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (21 * q.length + 20))
        (primitiveCfg program
          (cfg 0 regs q (pa ++ ab :: a) (pr ++ rb :: r) (pt ++ tb :: t) [] [] [] []))
        (primitiveCfg program
          ⟨none, e, ![q, pa ++ (ab || tb) :: a, pr ++ (rb || !tb) :: r,
            pt ++ tb :: t, [], [], [], []]⟩) := by
  obtain ⟨e, h⟩ := update_trace q pa pr pt a r t ab rb tb regs ha hr ht
  exact ⟨e, primitive_trace program h⟩

end Sudoku.GreedyQueryUpdateProgram
