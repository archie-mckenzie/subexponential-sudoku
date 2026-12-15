import Sudoku.Offset.OffsetWingBase

/-! Recover the parent coordinates of a row and a column from their
ranks in the smaller determinant. Column matching is by fibre rank. -/
namespace Sudoku.Frontier.Offset.Wing
open SimplexCall Leaf SimplexBlockSplit SimplexColorPair
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
    (ei : ∀ i, Order (I i)) (ea : ∀ i, Order (A i))
    (c : ∀ i, I i → Bool) (p : ∀ i, Pair (A i)) {b : ι → Bool}

abbrev Pos {I A : Type} [Fintype A] (c : I → Bool) (p : Pair A) (b : Bool) :=
  Fiber c b ⊕ Fiber p.1.1 b

abbrev num {I A : Type} [Fintype I] [Fintype A] (ei : Order I) (ea : Order A)
    (c : I → Bool) (p : Pair A) (b : Bool) : Pos c p b → ℕ :=
  sumRank (Border.fiber ei c b) (Border.fiber ea p.1.1 b)

theorem parent_row (hc : Fast B x (fun i => List.ofFn (c i ∘ ei i)))
    (hr : Fast B x (fun i => List.ofFn ((p i).1.1 ∘ ea i)))
    (hb : Fast B x (fun i => [b i]))
    (z : ∀ i, Pos (c i) (p i) (b i))
    (hz : Fast B x (fun i => unary (num (ei i) (ea i) (c i) (p i) (b i) (z i)))) :
    Fast B x (fun i => unary (sumRank (ei i) (ea i)
      (row (c i) (p i).1.1 (b i) (z i)))) := by
  refine sumCases (fun i => Border.fiber (ei i) (c i) (b i))
    (fun i => Border.fiber (ea i) (p i).1.1 (b i)) (z := z)
    hz (Border.fiber_size ei c hc hb) ?_ ?_
  · intro κ π u he hu
    apply (Rank.fiber_decode (fun j => ei (π j)) (fun j => c (π j)) (hc.reindex π)
      (hb.reindex π) u hu).congr
    intro j
    simp only [Function.comp_apply, he]
    rfl
  · intro κ π u he hu
    have h := Rank.fiber_decode (fun j => ea (π j)) (fun j => (p (π j)).1.1)
      (hr.reindex π) (hb.reindex π) u hu
    apply (((Border.color_size ei c hc).reindex π).add h).congr
    intro j
    simp only [Function.comp_apply, he]
    rfl

theorem parent_col (hc : Fast B x (fun i => List.ofFn (c i ∘ ei i)))
    (hr : Fast B x (fun i => List.ofFn ((p i).1.1 ∘ ea i)))
    (hs : Fast B x (fun i => List.ofFn ((p i).1.2 ∘ ea i)))
    (hb : Fast B x (fun i => [b i]))
    (z : ∀ i, Pos (c i) (p i) (b i))
    (hz : Fast B x (fun i => unary (num (ei i) (ea i) (c i) (p i) (b i) (z i)))) :
    Fast B x (fun i => unary (sumRank (ei i) (ea i)
      (col (c i) (p i).1.1 (p i).1.2 (Border.matching (ea i) (p i)) (b i) (z i)))) := by
  refine sumCases (fun i => Border.fiber (ei i) (c i) (b i))
    (fun i => Border.fiber (ea i) (p i).1.1 (b i)) (z := z)
    hz (Border.fiber_size ei c hc hb) ?_ ?_
  · intro κ π u he hu
    apply (Rank.fiber_decode (fun j => ei (π j)) (fun j => c (π j)) (hc.reindex π)
      (hb.reindex π) u hu).congr
    intro j
    simp only [Function.comp_apply, he]
    rfl
  · intro κ π u he hu
    have h := Border.match_lookup (fun j => ea (π j)) (fun j => p (π j))
      (hr.reindex π) (hs.reindex π) (hb.reindex π)
      (fun j => (Border.fiber (ea (π j)) (p (π j)).1.1 (b (π j))).symm (u j)) hu
    apply (((Border.color_size ei c hc).reindex π).add h).congr
    intro j
    simp only [Function.comp_apply, he, Equiv.apply_symm_apply]
    rfl

section
variable {W : Pool} {X Y R : Type} [Fintype Y] [Fintype X] [CommRing R]
    (ex : Order X) (ey : Order Y) (d : X → Bool) (q : Pair Y) (a : Bool)

omit [Fintype X] in
theorem parent_choice (eo : Options W) (site : X → W.X) (w : Pick W) (z : Pos d q a) :
    choice eo (site ∘ Subtype.val) w z = choice eo site w (row d q.1.1 a z) := by
  cases z <;> rfl

theorem num_lt (z : Pos d q a) :
    num ex ey d q a z < Fintype.card (Fiber d a) + Fintype.card (Fiber q.1.1 a) := by
  cases z with
  | inl u => exact ((Border.fiber ex d a).symm u).isLt.trans_le (Nat.le_add_right ..)
  | inr u => exact Nat.add_lt_add_left ((Border.fiber ey q.1.1 a).symm u).isLt _

theorem is_aux (z : Pos d q a) :
    decide (Fintype.card (Fiber d a) ≤ num ex ey d q a z) = z.isRight := by
  cases z with
  | inl u => exact decide_eq_false (Nat.not_le_of_lt ((Border.fiber ex d a).symm u).isLt)
  | inr u => exact decide_eq_true (Nat.le_add_right ..)

omit [Fintype X] in
theorem branch_value (M : Matrix (X ⊕ Y) (X ⊕ Y) R) (e : q.Match) (u v : Pos d q a) :
    q.branch M d e a u v =
      if a && u.isRight && v.isRight then 0
      else M (row d q.1.1 a u) (col d q.1.1 q.1.2 e a v) := by
  cases u <;> cases v <;>
    simp only [Pair.branch_ll, Pair.branch_lr, Pair.branch_rl, Pair.branch_rr,
      Sum.isRight_inl, Sum.isRight_inr, Bool.and_false, Bool.and_true]
  all_goals first | rfl | (split <;> simp_all [row, col])

end
end
end Sudoku.Frontier.Offset.Wing
