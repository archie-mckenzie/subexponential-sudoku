import Sudoku.Offset.OffsetScalar

/-! Repeated arithmetic operations on encoded ring elements. Every operation
runs the same fixed code on the input and the two current operands. The
accumulator size is bounded uniformly over all elements of the ring. -/
namespace Sudoku.Frontier.Offset.Scalar

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K) {n : ι → ℕ}

/-- Fold a finite sequence of operands by one encoded binary operation. -/
private theorem accumulate (f : ∀ i, Fin (n i) → K i) (s : ∀ i, ℕ → K i)
    (op : ∀ i, K i → K i → K i)
    (run : Fast (fun j : Arguments K => B j.1) (operands x r.rep)
      (fun j => r.rep j.1 (op j.1 j.2.1 j.2.2)))
    (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => r.rep j.1 (f j.1 j.2)))
    (h0 : r.Has (fun i => s i 0))
    (hs : ∀ i (j : Fin (n i)), s i (j.val+1) = op i (s i j.val) (f i j)) :
    r.Has (fun i => s i (n i)) := by
  apply Fast.iter (fun i j => r.rep i (s i j)) hn h0
  let J := Σ i, Fin (n i)
  let D := fun j : J => B j.1
  let y := fun j : J => pair (x j.1) (pair (unary j.2.val) (r.rep j.1 (s j.1 j.2.val)))
  have sz : Small D (fun j => (y j).length) := by
    have sa : Small D (fun j => (r.rep j.1 (s j.1 j.2.val)).length) :=
      r.size.reindex (fun j : J => ⟨j.1,s j.1 j.2.val⟩)
    refine (((hf.1.add hf.1).add (.const D 1)).add sa).mono ?_
    intro j
    simp only [y,pair_length]
    omega
  have inp : Fast D y y := Fast.refl sz
  let args := fun j : J => (⟨j.1,s j.1 j.2.val, f j.1 j.2⟩ : Arguments K)
  have elem := (inp.fst.pair inp.snd.fst).trans hf
  have result := (inp.fst.pair (inp.snd.snd.pair elem)).trans (run.reindex args)
  apply result.congr
  intro j
  change r.rep j.1 (op j.1 (s j.1 j.2.val) (f j.1 j.2)) =
    r.rep j.1 (s j.1 (j.2.val+1))
  rw [hs]

theorem sum (f : ∀ i, Fin (n i) → K i)
    (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => r.rep j.1 (f j.1 j.2))) :
    r.Has (fun i => ∑ j, f i j) := by
  let term := fun i (j : ℕ) => if h : j < n i then f i ⟨j,h⟩ else 0
  let s := fun i m => ∑ j ∈ Finset.range m, term i j
  have init : r.Has (fun i => s i 0) := r.zero.congr fun i => by simp [s]
  have step (i : ι) (j : Fin (n i)) : s i (j.val+1) = s i j.val + f i j := by
    simp only [s,Finset.sum_range_succ,term,dite_eq_left j.isLt]
  apply (r.accumulate f s (fun _ => (· + ·)) r.plus hn hf init step).congr
  intro i
  simp only [s,← Fin.sum_univ_eq_sum_range,term,dite_eq_left (Fin.isLt _)]

theorem prod (f : ∀ i, Fin (n i) → K i)
    (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => r.rep j.1 (f j.1 j.2))) :
    r.Has (fun i => ∏ j, f i j) := by
  let term := fun i (j : ℕ) => if h : j < n i then f i ⟨j,h⟩ else 1
  let s := fun i m => ∏ j ∈ Finset.range m, term i j
  have init : r.Has (fun i => s i 0) := r.one.congr fun i => by simp [s]
  have step (i : ι) (j : Fin (n i)) : s i (j.val+1) = s i j.val * f i j := by
    simp only [s,Finset.prod_range_succ,term,dite_eq_left j.isLt]
  apply (r.accumulate f s (fun _ => (· * ·)) r.times hn hf init step).congr
  intro i
  simp only [s,← Fin.prod_univ_eq_prod_range,term,dite_eq_left (Fin.isLt _)]

theorem pow {a : ∀ i, K i} (ha : r.Has a) (hn : Fast B x (fun i => unary (n i))) :
    r.Has (fun i => (a i)^(n i)) := by
  let J := Σ i, Fin (n i)
  let D := fun j : J => B j.1
  let y := fun j : J => pair (x j.1) (unary j.2.val)
  have sz : Small D (fun j => (y j).length) := by
    have sx : Small D (fun j => (x j.1).length) := ha.1.reindex Sigma.fst
    have sn : Small D (fun j => n j.1) := hn.small.reindex Sigma.fst
    refine (((sx.add (.const D 1)).add sx).add sn).mono ?_
    intro j
    simp only [y,pair_length,unary_length]
    exact Nat.add_le_add_left j.2.isLt.le _
  have elem := (Fast.refl sz).fst.trans (ha.reindex Sigma.fst)
  exact (r.prod (fun i _ => a i) hn elem).congr (fun i => by simp)

end Sudoku.Frontier.Offset.Scalar
