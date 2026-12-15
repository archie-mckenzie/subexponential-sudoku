import Sudoku.Offset.OffsetExhaust
import Sudoku.Offset.OffsetCutoff
import Sudoku.Offset.OffsetSize
import Sudoku.Offset.OffsetTest
import Sudoku.Offset.OffsetRecord

/-! Fixed programs on **all** forward candidate words. The guard works on
the length by taking a sixth root and two integer logarithms. The search
program has an independent specification at every size, even beyond the
range where the dispatcher will invoke it. -/

namespace Sudoku.Frontier.Offset
open SimplexSearch NativeSudokuDecision

/-- This expression uses only small constants in the program. -/
def useOffset (b : ℕ) : Bool :=
  decide (16 ≤ b.log2) && decide (67 ≤ SimplexSize.kOf b)

theorem useOffset_iff (b : ℕ) : useOffset b = true ↔ cutoff ≤ b := by
  rw [cutoff_iff, useOffset, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

theorem useExhaust_iff (b : ℕ) : useOffset b = false ↔ b < cutoff := by
  rw [Bool.eq_false_iff, ne_eq, useOffset_iff, not_le]

namespace Switch

abbrev Input := {bw : ℕ × Bits // bw.2.length = bw.1^6}
abbrev side (i : Input) := i.val.1
abbrev word (i : Input) := i.val.2

theorem readSide {B : ℕ → ℕ} (h : ∀ b, b ≤ B b) :
    Fast (B ∘ side) word (fun i => unary (side i)) := by
  have sm : Small (B ∘ side) (fun i => (word i).length) :=
    ((Small.base _).pow 6).mono fun i => i.property.le.trans (Nat.pow_le_pow_left (h _) 6)
  have raw : Fast (B ∘ side) word (fun i => unary (word i).length) := (Fast.refl sm).size
  exact (raw.nthRoot 6 (by decide)).congr fun i => by
    rw [show (word i).length = (side i)^6 from i.property,
      Nat.nthRoot_pow (by decide : (6:ℕ) ≠ 0)]

theorem guard : Fast side word (fun i => [useOffset (side i)]) := by
  have h : Fast side word (fun i => unary (side i)) :=
    readSide (B := id) fun _ => le_rfl
  exact ((Fast.const h.1 (unary 16)).le h.log2).and
    ((Fast.const h.1 (unary 67)).le (Size.kOf h))

def searchCost (b : ℕ) := b + Exhaust.count b

theorem exhaustive : Fast (searchCost ∘ side) word (fun i => [answer (side i) (word i)]) := by
  have h := readSide (B := searchCost) fun b => Nat.le_add_right b _
  exact Exhaust.fast (b := side) h (Fast.refl h.1) (fun i => i.property)
    ((Small.base _).mono fun i => Nat.le_add_left _ _)

/-- One fixed code and one exponent, uniform in both size and input. -/
def Computes (p : Code) (B : ℕ → ℕ) (f : ℕ → Bits → Bool) : Prop :=
  ∃ d : ℕ, ∀ (b : ℕ) (w : Bits), w.length = b^6 →
    ∃ n, Run p w [f b w] n ∧ n ≤ (B b + 2)^d

private theorem specialize {B : ℕ → ℕ} {f : ℕ → Bits → Bool}
    (h : Fast (B ∘ side) word (fun i => [f (side i) (word i)])) :
    ∃ p, Computes p B f := by
  obtain ⟨_,p,n,⟨d,hd⟩,run⟩ := h
  refine ⟨p,d,?_⟩
  intro b w hw
  let i : Input := ⟨(b,w),hw⟩
  exact ⟨n i, run i, hd i⟩

theorem guard_code : ∃ p, Computes p id (fun b _ => useOffset b) :=
  specialize guard

theorem search_code : ∃ p, Computes p searchCost answer :=
  specialize exhaustive

end Switch
end Sudoku.Frontier.Offset
