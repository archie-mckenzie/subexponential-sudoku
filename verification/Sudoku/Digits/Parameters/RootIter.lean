import OAI.Algorithms.SubexponentialSAT.CounterForPrograms
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic

/-! A finite counted loop for integer roots. The counter can be padded. Each
iteration tests one increment of the current root, preserving the numeric input.
The loop executes once per unit of that input. -/
namespace Sudoku.Frontier.DigitParamRootIter

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open BinaryArithmetic (toNat)

abbrev Data := State 8 16

def ports : CounterForPrograms.Ports 8 16 where
  register := ⟨Fin.castAdd 5, by intro i j h; exact Fin.ext (congrArg (fun a : Fin 8 => a.val) h)⟩
  counter := 1
  scratch := 2
  counter_ne_scratch := by decide

structure Invariant (p : ℕ) (xs : List Bool) (i : ℕ) (d : Data) : Prop where
  input : d.stacks 0 = xs
  root : toNat (d.stacks 3) = min i (Nat.nthRoot p (toNat xs))
  width : (d.stacks 3).length ≤ 2*i
  four : d.stacks 4 = []
  five : d.stacks 5 = []
  one : d.stacks 6 = [true]
  exponent : d.stacks 7 = p.bits
  work : ∀ j : Fin 16, 8 ≤ j.val → d.stacks j = []

theorem stable (p : ℕ) (xs : List Bool) :
    CounterForPrograms.FrameStable ports (Invariant p xs) := by
  intro i d e h hd
  have outside (j : Fin 16) (h1 : j ≠ 1) (h2 : j ≠ 2) : e.stacks j = d.stacks j :=
    (h j h1 h2).symm
  refine ⟨(outside 0 (by decide) (by decide)).trans hd.input, ?_, ?_,
    (outside 4 (by decide) (by decide)).trans hd.four,
    (outside 5 (by decide) (by decide)).trans hd.five,
    (outside 6 (by decide) (by decide)).trans hd.one,
    (outside 7 (by decide) (by decide)).trans hd.exponent, ?_⟩
  · rw [outside 3 (by decide) (by decide), hd.root]
  · rw [outside 3 (by decide) (by decide)]
    exact hd.width
  · intro j hj
    apply (outside j ?_ ?_).trans (hd.work j hj) <;> intro h <;> subst j <;> contradiction

def TrialSpec (p C : ℕ) (c : Cmd 8 16) : Prop :=
  ∀ d : Data, d.stacks 4 = [] → d.stacks 5 = [] →
    (∀ j : Fin 16, 8 ≤ j.val → d.stacks j = []) →
    d.stacks 6 = [true] → d.stacks 7 = p.bits →
    ∃ t rf w, Eval c t d ⟨rf, Function.update d.stacks 3 w⟩ ∧
      toNat w = (if (toNat (d.stacks 3)+1)^p ≤ toNat (d.stacks 0)
        then toNat (d.stacks 3)+1 else toNat (d.stacks 3)) ∧
      w.length ≤ (d.stacks 3).length + 2 ∧
      t ≤ C * ((d.stacks 0).length + (d.stacks 3).length + 2)^2

private def cost (C : ℕ) (xs : List Bool) (i : ℕ) := C * (xs.length + 2*i + 2)^2

private theorem callback (p C : ℕ) (hp : 0 < p) (c : Cmd 8 16) (hspec : TrialSpec p C c)
    (xs : List Bool) : CounterForPrograms.BodySpec ports c (Invariant p xs) (cost C xs) := by
  intro i d hi hs _
  obtain ⟨t, rf, w, h, hv, hl, ht⟩ := hspec d hi.four hi.five hi.work hi.one hi.exponent
  rw [hi.input, hi.root] at hv
  rw [hi.input] at ht
  have hiw := hi.width
  refine ⟨t, ⟨rf, Function.update d.stacks 3 w⟩, ?_, h, ?_, ?_, ?_⟩
  · exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : xs.length +
      (d.stacks 3).length + 2 ≤ xs.length + 2*i + 2) _))
  · simp [ports]
  · simpa [ports] using hs
  · refine ⟨by simpa using hi.input, ?_, ?_, by simpa using hi.four,
      by simpa using hi.five, by simpa using hi.one, by simpa using hi.exponent, ?_⟩
    · simp only [Function.update_self]
      split at hv <;> rename_i htest
      · have hle := (Nat.le_nthRoot_iff hp.ne').2 htest
        omega
      · have hlt := mt (Nat.le_nthRoot_iff hp.ne').1 htest
        omega
    · simp only [Function.update_self]
      omega
    · intro j hj
      have hj3 : j ≠ 3 := by intro he; subst j; contradiction
      simpa [hj3] using hi.work j hj

/-- Both iteration and binary decrement overhead are charged, including the
counter's entire padded width even when its value is small. -/
theorem run (p C : ℕ) (hp : 0 < p) (c : Cmd 8 16) (hspec : TrialSpec p C c)
    (xs : List Bool) (d : Data) (hi : Invariant p xs 0 d) (hc : d.stacks 1 = xs)
    (hs : d.stacks 2 = []) :
    ∃ t e, Eval (CounterForPrograms.forCmd ports c) t d e ∧
      Invariant p xs (toNat xs) e ∧ (e.stacks 1).length = xs.length ∧
      e.stacks 2 = [] ∧
      t ≤ (toNat xs)*C*(xs.length+2*(toNat xs)+2)^2 +
        (toNat xs+1)*(16*xs.length+16) := by
  obtain ⟨t,e, he, hI, _, hw, hs', ht⟩ :=
    CounterForPrograms.for_correct ports c (Invariant p xs) (cost C xs)
      (stable p xs) (callback p C hp c hspec xs) d hs hi
  change (e.stacks 1).length = (d.stacks 1).length at hw
  have hv : CounterPrograms.value (d.stacks ports.counter) = toNat xs := by
    change CounterPrograms.value (d.stacks 1) = _
    rw [hc,CounterPrograms.value_eq_toNat]
  rw [hv] at hI ht
  change t ≤ _ + _ * (16 * (d.stacks 1).length + 16) at ht
  rw [hc] at ht hw
  refine ⟨t,e,he,hI,hw,hs',ht.trans ?_⟩
  have hmono : Monotone (cost C xs) := by
    intro i j hij
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega :
      xs.length + 2*i + 2 ≤ xs.length + 2*j + 2) _)
  have hb := CounterForPrograms.budgetSum_le_mono (cost C xs) hmono (toNat xs)
  simpa only [cost, Nat.mul_assoc] using
    Nat.add_le_add_right hb ((toNat xs + 1)*(16 * xs.length + 16))

end Sudoku.Frontier.DigitParamRootIter
