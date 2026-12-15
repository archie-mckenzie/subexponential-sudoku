import Sudoku.Offset.OffsetLayoutRealAccept

/-! A bounded program updates one entry of the complete table. The
intermediate storage bound follows from the ranges of the coordinates,
independently of the choices made so far. -/
namespace Sudoku.Frontier.Offset.Layout.Real
open Finset SimplexOffsetScan
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {t w z d h : ι → ℕ}
  {own : ∀ i, Fin (t i) → Finset (Fin (w i))}
  {f : ∀ i, Fin (t i) → Fin (z i) × Fin (d i)}
  {a : ∀ i, Fin (t i)} {p : ∀ i, Fin (z i) × Fin (d i)}

theorem write (ht : Fast B x (fun i => unary (t i)))
    (hf : Fast B x (fun i => table (f i)))
    (ha : Fast B x (fun i => unary (a i).val))
    (hp : Fast B x (fun i => code (p i))) :
    Fast B x (fun i => table (Function.update (f i) (a i) (p i))) := by
  let I := Σ i, Fin (t i)
  let π : I → ι := Sigma.fst
  have env := enter ht
  have slot := lookup (f := fun j : I => f j.1) (a := fun j : I => j.2)
    (env.fst.trans (hf.reindex π)) env.snd
  have here := env.snd.natEq (env.fst.trans (ha.reindex π))
  apply Fast.vec (fun i u => code (Function.update (f i) (a i) (p i) u)) ht
  apply (here.cond (env.fst.trans (hp.reindex π)) slot).congr
  intro j
  by_cases hj : j.2 = a j.1
  · simp [π, hj]
  · simp [π, Fin.val_inj, hj]

theorem table_size (f : ∀ i, Fin (t i) → Fin (z i) × Fin (d i))
    (ht : Small B t) (hz : Small B z) (hd : Small B d) :
    Small B (fun i => (table (f i)).length) := by
  let I := Σ i, Fin (t i)
  let π : I → ι := Sigma.fst
  apply Small.vec (fun i u => code (f i u)) ht
  have left : Small (B ∘ π) (fun j : I => (unary (f j.1 j.2).1.val).length) :=
    (hz.reindex π).mono (fun j => (unary_length _).le.trans (f j.1 j.2).1.isLt.le)
  have right : Small (B ∘ π) (fun j : I => (unary (f j.1 j.2).2.val).length) :=
    (hd.reindex π).mono (fun j => (unary_length _).le.trans (f j.1 j.2).2.isLt.le)
  exact left.pair right

def stage {t w z d : ℕ} (own : Fin t → Finset (Fin w)) (h : ℕ)
    (slots : 0 < z * d) (k : ℕ) :=
  (run own h (seed slots) (positions z d) (cells t k)).1

theorem next (slots : ∀ i, 0 < z i * d i)
    (ht : Fast B x (fun i => unary (t i)))
    (hw : Fast B x (fun i => unary (w i)))
    (hz : Fast B x (fun i => unary (z i)))
    (hd : Fast B x (fun i => unary (d i)))
    (hh : Fast B x (fun i => unary (h i)))
    (ho : Fast B x (fun i => matrix (own i)))
    (ha : Fast B x (fun i => unary (a i).val))
    (hf : Fast B x (fun i => table (stage (own i) (h i) (slots i) (a i).val))) :
    Fast B x (fun i => table (stage (own i) (h i) (slots i) ((a i).val+1))) := by
  let g := fun i => stage (own i) (h i) (slots i) (a i).val
  let ok := fun i => accept (own i) (h i) (cells (t i) (a i).val).toFinset (g i) (a i)
  let loc := fun i => (first (ok i) (seed (slots i)) (positions (z i) (d i))).1
  have out : Fast B x (fun i => code (loc i)) := by
    apply pick ok slots hz hd
    let I := Σ i, Fin (z i * d i)
    let π : I → ι := Sigma.fst
    have env := enter (hz.mul hd)
    have div := env.fst.trans (hd.reindex π)
    exact eligible (own := fun j : I => own j.1) (a := fun j : I => a j.1)
      (p := fun j : I => finProdFinEquiv.symm j.2)
      (f := fun j : I => g j.1) (h := fun j : I => h j.1)
      (env.fst.trans (ht.reindex π)) (env.fst.trans (hw.reindex π))
      (env.fst.trans (hh.reindex π)) (env.fst.trans (ho.reindex π))
      (env.fst.trans (hf.reindex π)) (env.fst.trans (ha.reindex π))
      ((env.snd.div div).pair (env.snd.mod div))
  apply (write (f := g) (a := a) (p := loc) ht hf ha out).congr
  intro i
  unfold stage
  rw [cells_step]
  rfl

theorem generate (slots : ∀ i, 0 < z i * d i)
    (ht : Fast B x (fun i => unary (t i)))
    (hw : Fast B x (fun i => unary (w i)))
    (hz : Fast B x (fun i => unary (z i)))
    (hd : Fast B x (fun i => unary (d i)))
    (hh : Fast B x (fun i => unary (h i)))
    (ho : Fast B x (fun i => matrix (own i))) :
    Fast B x (fun i => table (stage (own i) (h i) (slots i) (t i))) := by
  let s i k := table (stage (own i) (h i) (slots i) k)
  apply Fast.iter s ht
  · exact Fast.vec (fun i _ => code (seed (slots i))) ht
      (Fast.const (enter ht).1 (pair [] []))
  let I := Σ i, Fin (t i)
  let π : I → ι := Sigma.fst
  have state := table_size (B := B ∘ π) (fun j : I =>
    stage (own j.1) (h j.1) (slots j.1) j.2.val)
    (ht.small.reindex π) (hz.small.reindex π) (hd.small.reindex π)
  have env := Fast.refl ((ht.1.reindex π).pair ((enter ht).snd.length.pair state))
  exact next (own := fun j : I => own j.1) (a := fun j : I => j.2)
    (z := z ∘ π) (d := d ∘ π) (h := h ∘ π) (fun j : I => slots j.1)
    (env.fst.trans (ht.reindex π)) (env.fst.trans (hw.reindex π))
    (env.fst.trans (hz.reindex π)) (env.fst.trans (hd.reindex π))
    (env.fst.trans (hh.reindex π)) (env.fst.trans (ho.reindex π))
    env.snd.fst env.snd.snd

end Sudoku.Frontier.Offset.Layout.Real
