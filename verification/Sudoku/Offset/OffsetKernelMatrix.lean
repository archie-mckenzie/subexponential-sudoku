import Sudoku.Offset.OffsetKernelMatrixTable

/-! A noncommutative product of a variable number of square matrices.
The accumulator is a single materialized matrix. Repeated lookups during
one multiplication cannot cause reevaluation of any preceding product. -/
namespace Sudoku.Frontier.Offset.Kernel.Mat

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {A K : ι → Type} [∀ i, Fintype (A i)] [∀ i, CommRing (K i)]
    [∀ i, DecidableEq (A i)] {r : Scalar B x K} {d : Domain B x A}

private theorem toFn {n : ℕ} {L : Type} [One L] (g : Fin n → L) :
    (List.range n).map (fun j => if hj : j < n then g ⟨j,hj⟩ else 1) = List.ofFn g := by
  apply List.ext_getElem (by simp)
  intro j hj h
  have lt : j < n := by simpa using h
  simp [lt]

theorem prod {n : ι → ℕ} (f : ∀ i, Fin (n i) → Matrix (A i) (A i) (K i))
    (hn : Fast B x (fun i => unary (n i)))
    (hf : Mat (r.pull Sigma.fst (ctx hn)) (d.pull Sigma.fst (ctx hn))
      (fun j => f j.1 j.2)) :
    Mat r d (fun i => (List.ofFn (f i)).prod) := by
  let term (i : ι) (j : ℕ) := if h : j < n i then f i ⟨j,h⟩ else 1
  let s (i : ι) (k : ℕ) := ((List.range k).map (term i)).prod
  have init : Fast B x (fun i => table r d i (s i 0)) := by
    apply (toTable (one r d)).congr
    intro i
    simp [s]
  have advance (i : ι) (j : Fin (n i)) :
      s i (j.val+1) = s i j.val * f i j := by
    simp only [s,List.range_succ,List.map_append,List.map_singleton,List.prod_append,
      List.prod_singleton,term,dite_eq_left j.isLt]
  apply fromTable
  suffices e : Fast B x (fun i => table r d i (s i (n i))) by
    apply e.congr
    intro i
    simp only [s,term,toFn]
  apply Fast.iter (fun i k => table r d i (s i k)) hn init
  let J := Σ i, Fin (n i)
  let π : J → ι := Sigma.fst
  let y := fun j : J => pair (x j.1) (pair (unary j.2.val)
    (table r d j.1 (s j.1 j.2.val)))
  have l : Small (B ∘ π) (fun j => (unary j.2.val).length) :=
    (hn.small.reindex π).mono fun j => (unary_length _).trans_le j.2.isLt.le
  have t := tableSmall (r.reindex π) (d.reindex π) (fun j : J => s j.1 j.2.val)
  have start : Fast (B ∘ π) y y := Fast.refl ((hn.1.reindex π).pair (l.pair t))
  let R := r.pull π start.fst
  let D := d.pull π start.fst
  have left : Mat R D (fun j => s j.1 j.2.val) :=
    fromTable (r := R) (d := D) (M := fun j => s j.1 j.2.val) start.snd.snd
  have right : Mat R D (fun j => f j.1 j.2) :=
    pull hf (id : J → J) (start.fst.pair start.snd.fst)
  apply (toTable (mul left right)).congr
  intro j
  rw [advance]
  rfl

end Sudoku.Frontier.Offset.Kernel.Mat
