import Sudoku.GreedyFingerprintFilterProgram
import Sudoku.GreedySelectedDriverProgram

/-!
Concrete callback for the framed fingerprint iterator. Both branches have
actual executions: the accepted branch initializes and runs the greedy
machine, serializes its container and cleans up; the rejected branch erases
the fingerprint. The cardinality filter and parser-flag resets are also paid.
-/

namespace Sudoku.GreedyFingerprintCallbackProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyAllFingerprintsProgram

abbrev Data := GreedyRoundProgram.Data
abbrev Code := GreedyRoundProgram.Code
abbrev command : Code := callback Native.ports Native.selectedDriver

/-- Filter cleanup restores exactly the initial stack contents when its
three fixed scratch ports were initially empty. No space growth is carried
into the selected-fingerprint controller's uniform boundary allowance. -/
theorem filter_stacks_eq (a b : Data)
    (h : GreedyFingerprintFilterProgram.Result a b)
    (h0 : a.stacks 0 = []) (h1 : a.stacks 1 = []) (h2 : a.stacks 2 = []) :
    b.stacks = a.stacks := by
  funext j
  by_cases hj0 : j = 0
  · subst j
    exact h.empty0.trans h0.symm
  by_cases hj1 : j = 1
  · subst j
    exact h.empty1.trans h1.symm
  by_cases hj2 : j = 2
  · subst j
    exact h.empty2.trans h2.symm
  exact h.frame j hj0 hj1 hj2

/-- The incoming callback may contain the parsed fingerprint, while all
other disposable ports are empty. The fixed initializer fills the masks and
fuel physically when the selected branch is taken. -/
def CleanInput (a : Data) : Prop :=
  ∀ j ∈ Native.completedScratch, j ≠ GreedyRoundProgram.Port.target → a.stacks j = []

structure Result {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a b : Data) : Prop where
  output : b.stacks Native.Port.output =
    if target.card < ell then true :: (Encoding.frame
      (GreedyActiveProgram.mask
        (GreedyContainers.container ground rows.toFinset ell d target)).reverse ++
          a.stacks Native.Port.output)
    else a.stacks Native.Port.output
  empty : ∀ j ∈ Native.completedScratch, b.stacks j = []
  frame : ∀ j, j ∉ Native.completedScratch → j ≠ Native.Port.output →
    b.stacks j = a.stacks j
  tag : b.regs 16 = false
  present : b.regs 17 = true
  found : b.regs 15 = false

/-- A callback emits at most one dense-mask record, including its escaped
frame and list tag. This is the storage increment used by the outer loop. -/
theorem Result.output_length_le {m : ℕ} {ground target : Finset (Fin m)}
    {rows : List (Finset (Fin m))} {ell d : ℕ} {a b : Data}
    (h : Result ground target rows ell d a b) :
    (b.stacks Native.Port.output).length ≤ (a.stacks Native.Port.output).length + 2 * m + 2 := by
  rw [h.output]
  split_ifs
  · simp only [List.length_cons, List.length_append, Encoding.length_frame,
      List.length_reverse, GreedyActiveProgram.mask_length]
    omega
  · omega

theorem Result.source {m : ℕ} {ground target : Finset (Fin m)}
    {rows : List (Finset (Fin m))} {ell d : ℕ} {a b : Data}
    (h : Result ground target rows ell d a b) :
    b.stacks Native.Port.source = a.stacks Native.Port.source :=
  h.frame Native.Port.source (by decide) (by decide)

def budget (m rowCount liveBits threshold ell : ℕ) : ℕ :=
  19 * m + 9 * ell + 34 +
    GreedySelectedDriverProgram.selectedBudget m rowCount liveBits threshold

/-- Full measured execution of the actual callback. Its only hypotheses are
representations and finite-family facts; there is no callback or round
execution premise. The same code and bound apply to every restricted
availability mask used by solution recovery. -/
theorem callback_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ) (a : Data)
    (hf : a.stacks GreedyRoundProgram.Port.family = GreedyRoundProgram.familyWire rows)
    (hg : a.stacks GreedyRoundProgram.Port.ground = GreedyActiveProgram.mask ground)
    (ht : a.stacks GreedyRoundProgram.Port.target = GreedyActiveProgram.mask target)
    (hk : a.stacks GreedyRoundProgram.Port.threshold = Subexp.UnaryCompare.encode (ell * d))
    (hw : a.stacks Native.Port.width = List.replicate m false)
    (hc : a.stacks GreedyRoundProgram.Port.copyScratch = [])
    (hell : (a.stacks Native.Port.ell).length = ell)
    (hclean : CleanInput a) (hbits : stackBits a.stacks ≤ B) :
    ∃ n b, n ≤ budget m rows.length B (ell * d) ell ∧
      Eval command n a b ∧ Result ground target rows ell d a b := by
  have h0 := hclean 0 (by decide) (by decide)
  have h1 := hclean 1 (by decide) (by decide)
  have h2 := hclean 2 (by decide) (by decide)
  obtain ⟨p, c, hp, he, hr⟩ :=
    GreedyFingerprintFilterProgram.prefix_eval a h0 h1 h2 hc
  have hs : c.stacks = a.stacks := filter_stacks_eq a c hr h0 h1 h2
  have hp' : p ≤ 17 * m + 9 * ell + 27 := by
    simpa only [ht, GreedyActiveProgram.mask_length, hell] using hp
  have hflag : c.regs 3 = decide (target.card < ell) := by
    have hcount : (GreedyActiveProgram.mask target).count true = target.card :=
      mask_count_true target
    simpa only [ht, hcount, hell] using hr.flag
  by_cases hkeep : target.card < ell
  · obtain ⟨q, e, hq, hselected, hout, hempty, hframe, hcontrol⟩ :=
      GreedySelectedDriverProgram.selected_eval ground target rows hn ell d hsmall B c
        (by simpa only [hs] using hf) (by simpa only [hs] using hg)
        (by simpa only [hs] using ht) (by simpa only [hs] using hk)
        (by simpa only [hs] using hw) (by simpa only [hs] using hc)
        (by simpa only [hs] using hbits)
    have hgtrue : c.regs 3 = true := by simpa [hkeep] using hflag
    have hbranch := (Eval.ite_true (no := discard Native.ports) hgtrue hselected).seq
      (GreedyFingerprintFilterProgram.restore_eval e)
    have hall := GreedyFingerprintFilterProgram.append_prefix Native.selectedDriver he hbranch
    refine ⟨_, GreedyFingerprintFilterProgram.restored e, ?_, hall, ?_⟩
    · unfold budget
      omega
    · refine ⟨?_, ?_, ?_, (GreedyFingerprintFilterProgram.restored_flags e).1,
        (GreedyFingerprintFilterProgram.restored_flags e).2.1,
        (GreedyFingerprintFilterProgram.restored_flags e).2.2⟩
      · simpa only [GreedyFingerprintFilterProgram.restored_stack, if_pos hkeep, hs] using hout
      · intro j hj
        exact hempty j hj
      · intro j hj hjo
        exact (hframe j hj hjo).trans (congrFun hs j)
  · have hgfalse : c.regs 3 = false := by simpa [hkeep] using hflag
    let e := CallWorkspace.clearedOne 52 0 1 c
    have hdiscard := GreedyFingerprintFilterProgram.discard_eval c
    have hbranch := (Eval.ite_false (yes := Native.selectedDriver) hgfalse hdiscard).seq
      (GreedyFingerprintFilterProgram.restore_eval e)
    have hall := GreedyFingerprintFilterProgram.append_prefix Native.selectedDriver he hbranch
    have htarget : (c.stacks 52).length = m := by
      rw [hs, ht]
      exact GreedyActiveProgram.mask_length target
    refine ⟨_, GreedyFingerprintFilterProgram.restored e, ?_, hall, ?_⟩
    · unfold budget
      rw [htarget]
      omega
    · refine ⟨?_, ?_, ?_, (GreedyFingerprintFilterProgram.restored_flags e).1,
        (GreedyFingerprintFilterProgram.restored_flags e).2.1,
        (GreedyFingerprintFilterProgram.restored_flags e).2.2⟩
      · simp [GreedyFingerprintFilterProgram.restored, e,
          CallWorkspace.clearedOne, StackRoutines.clearStacks, hs, hkeep, Native.Port.output]
      · intro j hj
        by_cases hjt : j = GreedyRoundProgram.Port.target
        · subst j
          simp [GreedyFingerprintFilterProgram.restored, e,
            CallWorkspace.clearedOne, StackRoutines.clearStacks]
        · simpa [GreedyFingerprintFilterProgram.restored, e,
            CallWorkspace.clearedOne, StackRoutines.clearStacks, hjt, hs] using hclean j hj hjt
      · intro j hj hjo
        have hjt : j ≠ GreedyRoundProgram.Port.target := by
          intro h
          subst j
          exact hj (by decide)
        simp [GreedyFingerprintFilterProgram.restored, e,
          CallWorkspace.clearedOne, StackRoutines.clearStacks, hjt, hs]

end Sudoku.GreedyFingerprintCallbackProgram
