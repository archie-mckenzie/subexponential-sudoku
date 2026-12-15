import Sudoku.Offset.OffsetStoreMatrixPanel

namespace Sudoku.Frontier.Offset.Runner.Panel
open SimplexCall Leaf
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
  (eo : ∀ i, Options (W i))
  (ei : ∀ i, Order (I i)) (ea : ∀ i, Order (A i))
  (site : ∀ i, I i → (W i).X)
  (M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i))
  (r : Scalar B x K)

theorem read (h : Fast B x (fun i => table (r.rep i) (eo i) (ei i) (ea i) (site i) (M i)))
    (hi : Small B (fun i => Fintype.card (I i)))
    (ho : Small (fun j : Ask W => B j.1) (fun j => Fintype.card ((W j.1).OptionAt j.2)))
    (hm : ∀ i, Reads (site i) (M i)) :
    MatrixData r eo ei ea site M := by
  refine ⟨h.fst,?_⟩
  let e := fun i => Rank.sum (ei i) (ea i)
  let Q := AskMat W I A
  let π : Q → ι := Sigma.fst
  let row := fun q : Q => (e q.1).symm q.2.2.1
  let col := fun q : Q => (e q.1).symm q.2.2.2
  let w := fun q : Q => width ei ea site q.1
  let j : ∀ q : Q, Fin (w q (row q)) :=
    fun q => index (eo q.1) (site q.1) q.2.1 (e q.1 (row q))
  have hn : Small B (dim I A) := (hi.add h.fst.small).mono fun _ => Fintype.card_sum.le
  have widthS := small_count ei ea site ho
  have sz (a : ∀ q : Q, Fin (dim I A q.1)) : Small (B ∘ π) (fun q => (unary (a q).val).length) := by
    simp only [unary_length]
    exact (hn.reindex π).mono fun _ => (a _).isLt.le
  have sj : Small (B ∘ π) (fun q => (unary (j q).val).length) := by
    simp only [unary_length]
    exact (widthS.reindex (fun q : Q => ⟨q.1,row q⟩)).mono fun q => (j q).isLt.le
  have y := Fast.refl ((h.1.reindex π).pair ((sz row).pair (sj.pair (sz col))))
  let f : Grid w := fun q => values eo ei ea site M r.rep q.1
  have tableRead : Fast (B ∘ π) (fun q => pair (x q.1) (pair (unary (row q).val) (pair (unary (j q).val) (unary (col q).val)))) (grid f) := by
    exact y.fst.trans (h.snd.reindex π)
  have re := read_grid f tableRead row j col y.snd.fst y.snd.snd.fst y.snd.snd.snd
  have comp (q : Q) :
      f q (row q) (j q) (col q) = r.rep q.1 (M q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    let row' := e q.1 (row q)
    let col' := e q.1 (col q)
    have hr : row' = q.2.2.1 := (e q.1).apply_symm_apply _
    have hc : col' = q.2.2.2 := (e q.1).apply_symm_apply _
    have eq := fixed (eo q.1) (site q.1) (hm q.1) q.2.1 row'
    refine (congrArg (r.rep q.1) (congrFun eq col')).trans ?_
    rw [hr,hc]
  have idx (q : Q) : (j q).val = choice (eo q.1) (site q.1) q.2.1 q.2.2.1 := by
    refine (choice_index (eo q.1) (site q.1) q.2.1 (e q.1 (row q))).symm.trans ?_
    exact congrArg (choice (eo q.1) (site q.1) q.2.1) ((e q.1).apply_symm_apply _)
  have out := re.congr (z := fun q => r.rep q.1 (M q.1 q.2.1 q.2.2.1 q.2.2.2)) comp
  simp only [sum_rank]
  simpa only [Function.comp_def,π,idx,row,col,e] using out

end
end Sudoku.Frontier.Offset.Runner.Panel
