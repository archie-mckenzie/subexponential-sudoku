import Sudoku.Offset.OffsetVec

/-! A ragged three-dimensional array. The number of possible local
assignments depends on the row. Row and column counts agree. -/
namespace Sudoku.Frontier.Offset.Runner.Panel
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}
  {width : ∀ i, Fin (n i) → ℕ}
abbrev Rows (n : ι → ℕ) := Σ i, Fin (n i)
abbrev Points (width : ∀ i, Fin (n i) → ℕ) := Σ j : Rows n, Fin (width j.1 j.2)
abbrev Cells (width : ∀ i, Fin (n i) → ℕ) := Σ k : Points width, Fin (n k.1.1)
abbrev Grid (width : ∀ i, Fin (n i) → ℕ) :=
  ∀ i, (r : Fin (n i)) → Fin (width i r) → Fin (n i) → Bits

def grid (f : Grid width) (i : ι) :=
  vec (n i) fun r => vec (width i r) fun j => vec (n i) (f i r j)

theorem small_grid (f : Grid width) (hn : Small B n)
    (hw : Small (fun r : Rows n => B r.1) (fun r => width r.1 r.2))
    (hf : Small (fun c : Cells width => B c.1.1.1)
      (fun c => (f c.1.1.1 c.1.1.2 c.1.2 c.2).length)) :
    Small B (fun i => (grid f i).length) := by
  unfold grid
  apply Small.vec _ hn
  apply Small.vec _ hw
  exact Small.vec _ (hn.reindex (fun j : Points width => j.1.1)) hf

theorem fast_grid (f : Grid width) (hn : Fast B x (fun i => unary (n i)))
    (hw : Fast (fun r : Rows n => B r.1) (fun r => pair (x r.1) (unary r.2.val))
      (fun r => unary (width r.1 r.2)))
    (hf : Fast (fun c : Cells width => B c.1.1.1)
      (fun c => pair (x c.1.1.1) (pair (unary c.1.1.2.val)
        (pair (unary c.1.2.val) (unary c.2.val))))
      (fun c => f c.1.1.1 c.1.1.2 c.1.2 c.2)) :
    Fast B x (grid f) := by
  unfold grid
  apply Fast.vec _ hn
  apply Fast.vec _ hw
  let J := Points width
  let v := fun z : J => pair (pair (x z.1.1) (unary z.1.2.val)) (unary z.2.val)
  have hs : Small (fun z : J => B z.1.1) (fun z => (unary z.2.val).length) := by
    simp only [unary_length]
    exact (hw.small.reindex (fun z : J => z.1)).mono fun z => z.2.isLt.le
  have idv : Fast (fun z : J => B z.1.1) v v :=
    Fast.refl ((hw.1.reindex (fun z : J => z.1)).pair hs)
  have len := idv.fst.fst.trans (hn.reindex (fun z : J => z.1.1))
  apply Fast.vec _ len
  have hc : Small (fun c : Cells width => B c.1.1.1) (fun c => (unary c.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex (fun c : Cells width => c.1.1.1)).mono fun c => c.2.isLt.le
  have u := Fast.refl ((idv.1.reindex (fun c : Cells width => c.1)).pair hc)
  exact (u.fst.fst.fst.pair (u.fst.fst.snd.pair (u.fst.snd.pair u.snd))).trans hf

theorem read_grid (f : Grid width) (hf : Fast B x (grid f))
    (r : ∀ i, Fin (n i)) (j : ∀ i, Fin (width i (r i))) (c : ∀ i, Fin (n i))
    (hr : Fast B x (fun i => unary (r i).val))
    (hj : Fast B x (fun i => unary (j i).val))
    (hc : Fast B x (fun i => unary (c i).val)) :
    Fast B x (fun i => f i (r i) (j i) (c i)) := by
  unfold grid at hf
  exact ((hf.get (j := r) hr).get (j := j) hj).get (j := c) hc

end Sudoku.Frontier.Offset.Runner.Panel
