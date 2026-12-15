import Sudoku.Offset.OffsetBorderMatchBase
import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetNatBits
import Sudoku.Offset.OffsetTest

/-! Scanning a color vector computes the rank of a given position. Scanning
all such ranks computes the position of a given rank. These work even for
the empty color class, where there are no admissible rank queries. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexColorPair SimplexBlockSplit Finset
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A : ι → Type} [∀ i, Fintype (A i)]
  (e : ∀ i, Fin (Fintype.card (A i)) ≃ A i)
  (c : ∀ i, A i → Bool) {b : ι → Bool}

theorem matchArg {n : ι → ℕ} (h : Fast B x (fun i => unary (n i))) :
    let y := fun j : Σ i, Fin (n i) => pair (x j.1) (unary j.2.val)
    Fast (fun j => B j.1) y y := by
  apply Fast.refl
  apply Small.pair (h.1.reindex (fun j : Σ i, Fin (n i) => j.1))
  simp only [unary_length]
  exact (h.small.reindex (fun j : Σ i, Fin (n i) => j.1)).mono fun j => j.2.isLt.le

theorem color_size (hc : Fast B x (fun i => List.ofFn (c i ∘ e i))) :
    Fast B x (fun i => unary (Fintype.card (A i))) :=
  hc.size.congr fun i => by simp [unary]

theorem color_get (hc : Fast B x (fun i => List.ofFn (c i ∘ e i)))
    (j : ∀ i, Fin (Fintype.card (A i)))
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => [c i (e i (j i))]) := by
  apply (hc.bit hj).congr
  intro i
  simp

theorem prior_fast (hc : Fast B x (fun i => List.ofFn (c i ∘ e i)))
    (hb : Fast B x (fun i => [b i])) {k : ι → ℕ}
    (hk : Fast B x (fun i => unary (k i))) :
    Fast B x (fun i => unary (prior (e i) (c i) (b i) (k i))) := by
  let f := fun i (j : Fin (Fintype.card (A i))) =>
    decide (c i (e i j) = b i ∧ j.val < k i)
  have h := color_size e c hc
  have arg := matchArg h
  have col := color_get (fun j : Σ i, Fin (Fintype.card (A i)) => e j.1)
    (fun j => c j.1) (arg.fst.trans (hc.reindex Sigma.fst)) (fun j => j.2) arg.snd
  have he := col.eq (arg.fst.trans (hb.reindex Sigma.fst))
  have hi := arg.snd.lt (arg.fst.trans (hk.reindex Sigma.fst))
  apply (Fast.countFin f h ((he.and hi).congr ?_)).congr
  · intro i
    simp [prior,f]
  · intro j
    simp [f]

theorem fiber_size (hc : Fast B x (fun i => List.ofFn (c i ∘ e i)))
    (hb : Fast B x (fun i => [b i])) :
    Fast B x (fun i => unary (Fintype.card (Fiber (c i) (b i)))) :=
  (prior_fast e c hc hb (color_size e c hc)).congr (fun _i => congrArg unary (prior_full ..))

theorem fiber_lookup (hc : Fast B x (fun i => List.ofFn (c i ∘ e i)))
    (hb : Fast B x (fun i => [b i]))
    (j : ∀ i, Fin (Fintype.card (Fiber (c i) (b i))))
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => unary ((e i).symm (fiber (e i) (c i) (b i) (j i)).val).val) := by
  let f := fun i (k : Fin (Fintype.card (A i))) =>
    decide (prior (e i) (c i) (b i) (k.val+1) ≤ (j i).val)
  have h := color_size e c hc
  have arg := matchArg h
  have hp := prior_fast (fun k : Σ i, Fin (Fintype.card (A i)) => e k.1)
    (fun k => c k.1) (arg.fst.trans (hc.reindex Sigma.fst)) (arg.fst.trans (hb.reindex Sigma.fst))
    (arg.snd.add (Fast.const arg.1 (unary 1)))
  have ok := hp.le (arg.fst.trans (hj.reindex Sigma.fst))
  apply (Fast.countFin f h ok).congr
  intro i
  simp only [f,decide_eq_true_eq,lookup]

variable (p : ∀ i, Pair (A i))

theorem match_lookup (hr : Fast B x (fun i => List.ofFn ((p i).1.1 ∘ e i)))
    (hs : Fast B x (fun i => List.ofFn ((p i).1.2 ∘ e i)))
    (hb : Fast B x (fun i => [b i]))
    (j : ∀ i, Fin (Fintype.card (Fiber (p i).1.1 (b i))))
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => unary ((e i).symm (matching (e i) (p i) (b i)
      (fiber (e i) (p i).1.1 (b i) (j i))).val).val) := by
  have _ := hr
  apply (fiber_lookup e (fun i => (p i).1.2) hs hb
    (fun i => finCongr ((p i).2 (b i)) (j i)) hj).congr
  intro i
  simp only [matching,Equiv.trans_apply,Equiv.symm_apply_apply]

theorem perm_lookup (hr : Fast B x (fun i => List.ofFn ((p i).1.1 ∘ e i)))
    (hs : Fast B x (fun i => List.ofFn ((p i).1.2 ∘ e i)))
    (j : ∀ i, Fin (Fintype.card (A i))) (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => unary (perm (e i) (p i) (j i)).val) := by
  let t := fun i => (p i).1.1 (e i (j i))
  have ht : Fast B x (fun i => [t i]) := color_get e _ hr j hj
  let a : ∀ i, Fiber (p i).1.1 (t i) := fun i => ⟨e i (j i),rfl⟩
  let q := fun i => (fiber (e i) (p i).1.1 (t i)).symm (a i)
  have hq : Fast B x (fun i => unary (q i).val) :=
    (prior_fast e _ hr ht hj).congr fun i => by simp [q, fiber_rank, a]
  apply (match_lookup e p hr hs ht q hq).congr
  intro i
  simp only [q,Equiv.apply_symm_apply]
  rfl

end
end Sudoku.Frontier.Offset.Border
