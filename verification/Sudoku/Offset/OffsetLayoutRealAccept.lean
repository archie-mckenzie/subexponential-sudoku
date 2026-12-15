import Sudoku.Offset.OffsetLayoutRealBase

/-! Slot eligibility by scans of the already processed targets, the
arithmetic owner masks and the placement table. -/
namespace Sudoku.Frontier.Offset.Layout.Real
open Finset SimplexOffsetScan SimplexOffsetBalance

def matrix {t w : ℕ} (own : Fin t → Finset (Fin w)) : Bits :=
  vec t (fun a => vec w (fun y => [decide (y ∈ own a)]))

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {t w z d h : ι → ℕ}
  {own : ∀ i, Fin (t i) → Finset (Fin (w i))}
  {f : ∀ i, Fin (t i) → Fin (z i) × Fin (d i)}
  {a : ∀ i, Fin (t i)} {y : ∀ i, Fin (w i)}
  {p : ∀ i, Fin (z i) × Fin (d i)}

theorem lookup (hf : Fast B x (fun i => table (f i)))
    (ha : Fast B x (fun i => unary (a i).val)) :
    Fast B x (fun i => code (f i (a i))) :=
  Fast.get (f := fun i j => code (f i j)) (j := a) hf ha

theorem member (ho : Fast B x (fun i => matrix (own i)))
    (ha : Fast B x (fun i => unary (a i).val))
    (hy : Fast B x (fun i => unary (y i).val)) :
    Fast B x (fun i => [decide (y i ∈ own i (a i))]) :=
  Fast.get (j := y) (f := fun i k => [decide (k ∈ own i (a i))])
    (Fast.get (j := a) (f := fun i j => vec (w i) (fun k => [decide (k ∈ own i j)]))
      ho ha) hy

theorem unused (ht : Fast B x (fun i => unary (t i)))
    (hf : Fast B x (fun i => table (f i)))
    (ha : Fast B x (fun i => unary (a i).val))
    (hp : Fast B x (fun i => code (p i))) :
    Fast B x (fun i => [decide (∀ j ∈ (cells (t i) (a i).val).toFinset, f i j ≠ p i)]) := by
  let I := Σ i, Fin (t i)
  let π : I → ι := Sigma.fst
  have env := enter ht
  have slot := lookup (f := fun j : I => f j.1) (a := fun j : I => j.2)
    (env.fst.trans (hf.reindex π)) env.snd
  have early := env.snd.lt (env.fst.trans (ha.reindex π))
  have same := slot.eq (env.fst.trans (hp.reindex π))
  have hit := Fast.anyFin (fun i j =>
    decide (j.val < (a i).val) && decide (code (f i j) = code (p i))) ht (early.and same)
  apply hit.not.congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [cells_set,code_inj.eq_iff]

theorem count (ht : Fast B x (fun i => unary (t i)))
    (ho : Fast B x (fun i => matrix (own i)))
    (hf : Fast B x (fun i => table (f i)))
    (ha : Fast B x (fun i => unary (a i).val))
    (hy : Fast B x (fun i => unary (y i).val))
    (hp : Fast B x (fun i => code (p i))) :
    Fast B x (fun i => unary (load (own i) (cells (t i) (a i).val).toFinset
      (f i) (y i) (p i).1)) := by
  let I := Σ i, Fin (t i)
  let π : I → ι := Sigma.fst
  have env := enter ht
  have ok := member (own := fun j : I => own j.1) (a := fun j : I => j.2)
    (y := fun j : I => y j.1) (env.fst.trans (ho.reindex π)) env.snd
    (env.fst.trans (hy.reindex π))
  have slot := lookup (f := fun j : I => f j.1) (a := fun j : I => j.2)
    (env.fst.trans (hf.reindex π)) env.snd
  have early := env.snd.lt (env.fst.trans (ha.reindex π))
  have same := slot.fst.natEq (env.fst.trans (hp.fst.reindex π))
  have out := Fast.countFin (fun i j => decide (j.val < (a i).val) &&
      (decide (y i ∈ own i j) && decide ((f i j).1.val = (p i).1.val)))
    ht (early.and (ok.and same))
  apply out.congr
  intro i
  simp [load,cells_set,Finset.filter_filter,Fin.val_inj]

theorem eligible (ht : Fast B x (fun i => unary (t i)))
    (hw : Fast B x (fun i => unary (w i)))
    (hh : Fast B x (fun i => unary (h i)))
    (ho : Fast B x (fun i => matrix (own i)))
    (hf : Fast B x (fun i => table (f i)))
    (ha : Fast B x (fun i => unary (a i).val))
    (hp : Fast B x (fun i => code (p i))) :
    Fast B x (fun i => [accept (own i) (h i) (cells (t i) (a i).val).toFinset
      (f i) (a i) (p i)]) := by
  let I := Σ i, Fin (w i)
  let π : I → ι := Sigma.fst
  have env := enter hw
  have ok := member (own := fun j : I => own j.1) (a := fun j : I => a j.1)
    (y := fun j : I => j.2) (env.fst.trans (ho.reindex π))
    (env.fst.trans (ha.reindex π)) env.snd
  have q := count (own := fun j : I => own j.1) (f := fun j : I => f j.1)
    (a := fun j : I => a j.1) (y := fun j : I => j.2) (p := fun j : I => p j.1)
    (env.fst.trans (ht.reindex π)) (env.fst.trans (ho.reindex π))
    (env.fst.trans (hf.reindex π)) (env.fst.trans (ha.reindex π))
    env.snd (env.fst.trans (hp.reindex π))
  have allGood := Fast.allFin (fun i y => !decide (y ∈ own i (a i)) ||
    decide (load (own i) (cells (t i) (a i).val).toFinset (f i) y (p i).1 < h i))
    hw (ok.not.or (q.lt (env.fst.trans (hh.reindex π))))
  have empty := unused (f := f) (a := a) (p := p) ht hf ha hp
  apply (empty.and allGood).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,accept,imp_iff_not_or]

end Sudoku.Frontier.Offset.Layout.Real
