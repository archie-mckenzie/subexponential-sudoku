import Sudoku.Offset.OffsetScalarOps
import Sudoku.Offset.OffsetScalarPull
import Sudoku.Offset.OffsetSizeChoose
import Sudoku.Offset.SimplexTaperPacketCore
import Sudoku.Offset.SimplexTaperShellBinomial

/-! Uniform scalar operations used by the packet kernel. Each coordinate
test runs on the same program, even when its dimension varies. -/
namespace Sudoku.Frontier.Offset.Kernel.Factor

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K : ι → Type} [∀ i, CommRing (K i)] (r : Scalar B x K)

theorem input {n : ι → ℕ} (hn : Fast B x (fun j => unary (n j))) :
    let z := fun p : Σ j, Fin (n j) => pair (x p.1) (unary p.2.val)
    Fast (fun p => B p.1) z z := by
  let π : (Σ j, Fin (n j)) → ι := Sigma.fst
  have hl : Small (B ∘ π) (fun p => (unary p.2.val).length) :=
    (hn.small.reindex π).mono (fun p => by rw [unary_length]; exact p.2.isLt.le)
  exact Fast.refl ((hn.1.reindex π).pair hl)

theorem ofNat {n : ι → ℕ} (hn : Fast B x (fun j => unary (n j))) :
    r.Has (fun j => (n j : K j)) := by
  have hh := (input hn).fst.trans (r.one.reindex Sigma.fst)
  exact (r.sum (fun _ _ => 1) hn hh).congr fun j => by simp

theorem diag {A : ι → Type} [∀ j, DecidableEq (A j)]
    {a b : ∀ j, A j} {f : ∀ j, A j → Bits} (inj : ∀ j, Function.Injective (f j))
    (ha : Fast B x (fun j => f j (a j))) (hb : Fast B x (fun j => f j (b j))) :
    r.Has (fun j => (1 : Matrix (A j) (A j) (K j)) (a j) (b j)) := by
  apply ((ha.eq hb).cond r.one r.zero).congr
  intro j
  simp only [Matrix.one_apply,decide_eq_true_eq,(inj j).eq_iff]
  split <;> rfl

open SimplexTaperPacket SimplexTaperShellPoly
variable {h S J : ι → ℕ}
    {k : ∀ j, Fin (h j)} {w : ∀ j, Fin (h j) → K j}
    {a b : ∀ j, Key (h j) (S j) (J j)}

private theorem multCheck
    (hh : Fast B x (fun i => unary (h i)))
    (ha : Fast B x (fun i => vec (h i) (fun j => unary (powers (a i) j))))
    (hb : Fast B x (fun i => vec (h i) (fun j => unary (powers (b i) j))))
    (hk : Fast B x (fun i => unary (k i).val)) :
    Fast B x (fun i => [decide (Finsupp.single (k i) 1 + powers (b i) = powers (a i))]) := by
  let f := fun i (j : Fin (h i)) =>
    decide ((if (k i).val = j.val then 1 else 0) + powers (b i) j = powers (a i) j)
  let π : (Σ i, Fin (h i)) → ι := Sigma.fst
  have c := input hh
  have af := (c.fst.trans (ha.reindex π)).get (n := fun p : Σ i, Fin (h i) => h p.1) (j := fun p => p.2) c.snd
  have bf := (c.fst.trans (hb.reindex π)).get (n := fun p : Σ i, Fin (h i) => h p.1) (j := fun p => p.2) c.snd
  have kf := c.fst.trans (hk.reindex π)
  have kstep : Fast (fun p : Σ i, Fin (h i) => B p.1)
      (fun p => pair (x p.1) (unary p.2.val))
      (fun p => unary (if (k p.1).val = p.2.val then 1 else 0)) := by
    apply ((kf.natEq c.snd).cond (Fast.const c.1 (unary 1))
      (Fast.const c.1 (unary 0))).congr
    intro j
    simp only [decide_eq_true_eq,π]
    split <;> rfl
  apply (Fast.allFin f hh ((kstep.add bf).natEq af)).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,f]
  constructor
  · intro e
    ext j
    simpa only [Finsupp.add_apply,Finsupp.single_apply,Fin.val_inj] using e j
  · intro e j
    simpa only [Finsupp.add_apply,Finsupp.single_apply,Fin.val_inj] using
      DFunLike.congr_fun e j

theorem multEntry
    (hh : Fast B x (fun i => unary (h i)))
    (ha : Fast B x (fun i => vec (h i) (fun j => unary (powers (a i) j))))
    (hb : Fast B x (fun i => vec (h i) (fun j => unary (powers (b i) j))))
    (hk : Fast B x (fun i => unary (k i).val)) :
    r.Has (fun j => mult (K j) (S j) (J j) (k j) (a j) (b j)) := by
  apply ((multCheck hh ha hb hk).cond r.one r.zero).congr
  intro j
  simp only [mult,Matrix.of_apply,decide_eq_true_eq]
  split <;> rfl

theorem transEntry
    (hh : Fast B x (fun i => unary (h i)))
    (sm : Small B (fun i => 2^(S i)))
    (ha : Fast B x (fun i => vec (h i) (fun j => unary (powers (a i) j))))
    (hb : Fast B x (fun i => vec (h i) (fun j => unary (powers (b i) j))))
    (hw : Fast B x (fun i => vec (h i) (fun j => r.rep i (w i j)))) :
    r.Has (fun j => SimplexTaperShellPoly.trans (S j) (J j) (w j) (a j) (b j)) := by
  let f := fun i (j : Fin (h i)) =>
    ((powers (b i) j).choose (powers (a i) j) : K i) * w i j ^ (powers (b i) j - powers (a i) j)
  let π : (Σ i, Fin (h i)) → ι := Sigma.fst
  have c := input hh
  let r' := r.pull π c.fst
  have af := (c.fst.trans (ha.reindex π)).get (n := fun p : Σ i, Fin (h i) => h p.1) (j := fun p => p.2) c.snd
  have bf := (c.fst.trans (hb.reindex π)).get (n := fun p : Σ i, Fin (h i) => h p.1) (j := fun p => p.2) c.snd
  have wf := (c.fst.trans (hw.reindex π)).get (n := fun p : Σ i, Fin (h i) => h p.1) (j := fun p => p.2) c.snd
  have bd : Small (B ∘ π) (fun p => 2^(powers (b p.1) p.2)) := by
    apply (sm.reindex π).mono
    intro p
    apply Nat.pow_le_pow_right (by decide)
    exact (Finset.single_le_sum (f := fun j => powers (b p.1) j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2)).trans
        ((Nat.le_add_left _ _).trans_eq (power_total (b p.1)))
  have cf := ofNat r' (bf.choose af bd)
  have pf := r'.pow (a := fun p => w p.1 p.2) wf (bf.sub af)
  exact (r.prod f hh (r'.mul cf pf)).congr
    fun j => congrArg (r.rep j) (SimplexTaperShellBinomial.entry (w j) (b j) (a j)).symm

end Sudoku.Frontier.Offset.Kernel.Factor
