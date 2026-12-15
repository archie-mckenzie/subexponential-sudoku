import Sudoku.Offset.OffsetWingIndex

/-! Compile the child matrix query by changing the two ranks while
preserving the original row's local choice. The upper colour discards
the auxiliary-to-auxiliary square. -/
namespace Sudoku.Frontier.Offset.Wing
open SimplexCall Leaf SimplexBlockSplit SimplexColorPair
noncomputable section

variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits}
    {K : ι → Type} [∀ i, CommRing (K i)]
    {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
    {r : Scalar B x K} {eo : ∀ i, Options (W i)} {ei : ∀ i, Order (I i)}
    {ea : ∀ i, Order (A i)} {site : ∀ i, I i → (W i).X}
    {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}
    (hm : MatrixData r eo ei ea site M)
    (c : ∀ i, I i → Bool) (p : ∀ i, Pair (A i)) (b : ι → Bool)
    (hc : Fast B x (fun i => List.ofFn (c i ∘ ei i)))
    (hr : Fast B x (fun i => List.ofFn ((p i).1.1 ∘ ea i)))
    (hs : Fast B x (fun i => List.ofFn ((p i).1.2 ∘ ea i)))
    (hb : Fast B x (fun i => [b i]))
    (π : κ → ι) (a : ∀ j, Pick (W (π j)))
    (u v : ∀ j, Pos (c (π j)) (p (π j)) (b (π j)))

include hm hc hr hb in
theorem query_id :
    let y := fun j => pair (x (π j))
      (pair (unary (num (ei (π j)) (ea (π j)) (c (π j)) (p (π j)) (b (π j)) (u j)))
        (pair (unary (choice (eo (π j)) (site (π j) ∘ Subtype.val) (a j) (u j)))
          (unary (num (ei (π j)) (ea (π j)) (c (π j)) (p (π j)) (b (π j)) (v j)))))
    Fast (B ∘ π) y y := by
  apply Fast.refl
  have d := ((Border.fiber_size ei c hc hb).small.add
    (Border.fiber_size ea (fun i => (p i).1.1) hr hb).small).reindex π
  refine Small.pair (hb.1.reindex π) (Small.pair ?_ (Small.pair ?_ ?_))
  · simp only [unary_length]
    exact d.mono fun j => (num_lt _ _ _ _ _ (u j)).le
  · have h := hm.entry.1.reindex (fun j : κ =>
      ⟨π j, a j, row (c (π j)) (p (π j)).1.1 (b (π j)) (u j),
        row (c (π j)) (p (π j)).1.1 (b (π j)) (v j)⟩)
    apply h.mono
    intro j
    simp only [Function.comp_apply, pair_length]
    rw [parent_choice (c (π j)) (p (π j)) (b (π j))]
    omega
  · simp only [unary_length]
    exact d.mono fun j => (num_lt _ _ _ _ _ (v j)).le

include hm hc hr hs hb in
theorem query :
    Fast (B ∘ π) (fun j => pair (x (π j))
      (pair (unary (num (ei (π j)) (ea (π j)) (c (π j)) (p (π j)) (b (π j)) (u j)))
        (pair (unary (choice (eo (π j)) (site (π j) ∘ Subtype.val) (a j) (u j)))
          (unary (num (ei (π j)) (ea (π j)) (c (π j)) (p (π j)) (b (π j)) (v j))))))
      (fun j => r.rep (π j) ((p (π j)).branch (M (π j) (a j)) (c (π j))
        (Border.matching (ea (π j)) (p (π j))) (b (π j)) (u j) (v j))) := by
  have q := query_id hm c p b hc hr hb π a u v
  have z := q.fst
  have hz := z.trans (hb.reindex π)
  have h₁ := z.trans (hc.reindex π)
  have h₂ := z.trans (hr.reindex π)
  have h₃ := z.trans (hs.reindex π)
  have rowNo := parent_row (fun j => ei (π j)) (fun j => ea (π j)) (fun j => c (π j))
    (fun j => p (π j)) h₁ h₂ hz u q.snd.fst
  have colNo := parent_col (fun j => ei (π j)) (fun j => ea (π j)) (fun j => c (π j))
    (fun j => p (π j)) h₁ h₂ h₃ hz v q.snd.snd.snd
  let t : κ → AskMat W I A := fun j =>
    ⟨π j, a j, row (c (π j)) (p (π j)).1.1 (b (π j)) (u j),
      col (c (π j)) (p (π j)).1.1 (p (π j)).1.2
        (Border.matching (ea (π j)) (p (π j))) (b (π j)) (v j)⟩
  have digit := q.snd.snd.fst.congr fun j =>
    congrArg unary (parent_choice (c (π j)) (p (π j)) (b (π j))
      (eo (π j)) (site (π j)) (a j) (u j))
  have value := (z.pair (rowNo.pair (digit.pair colNo))).trans (hm.entry.reindex t)
  have dim := z.trans ((Border.fiber_size ei c hc hb).reindex π)
  have test := (hz.and (dim.le q.snd.fst)).and (dim.le q.snd.snd.snd)
  apply (test.cond (z.trans (r.zero.reindex π)) value).congr
  intro j
  simp only [Function.comp_apply, branch_value, is_aux, t]
  split <;> rfl

include hm hc hr hs hb in
theorem split :
    MatrixData (I := fun i => Fiber (c i) (b i)) (A := fun i => Fiber (p i).1.1 (b i))
      r eo (fun i => Border.fiber (ei i) (c i) (b i))
      (fun i => Border.fiber (ea i) (p i).1.1 (b i))
      (fun i => site i ∘ Subtype.val)
      (fun i a => (p i).branch (M i a) (c i) (Border.matching (ea i) (p i)) (b i)) where
  border := Border.fiber_size ea (fun i => (p i).1.1) hr hb
  entry := query hm c p b hc hr hs hb
    (fun j : AskMat W (fun i => Fiber (c i) (b i)) (fun i => Fiber (p i).1.1 (b i)) =>
      j.1) (fun j => j.2.1) (fun j => j.2.2.1) (fun j => j.2.2.2)

end
end Sudoku.Frontier.Offset.Wing
