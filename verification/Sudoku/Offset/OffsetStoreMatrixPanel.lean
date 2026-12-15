import Sudoku.Offset.OffsetStoreMatrixBase
import Sudoku.Offset.OffsetStoreMatrixGrid

/-! From uniform site and entry queries to explicit rectangular memory,
and from a stored panel back to the same query interface. -/
namespace Sudoku.Frontier.Offset.Runner.Panel
open SimplexCall Leaf
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
  {ex : ∀ i, Sites (W i)} (eo : ∀ i, Options (W i))
  (ei : ∀ i, Order (I i)) (ea : ∀ i, Order (A i))
  {s : ∀ i, Finset (W i).X} (site : ∀ i, I i → (W i).X)
  {t : ∀ i j, (W i).OptionAt j → K i}
  (M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i))

abbrev dim (I A : ι → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (A i)] :=
  fun i => Fintype.card (I i ⊕ A i)

def width (i : ι) (r : Fin (dim I A i)) :=
  count (W := W i) (site i) (Rank.sum (ei i) (ea i) r)

def values (rep : ∀ i, K i → Bits) : Grid (width ei ea site) :=
  fun i row j col =>
    let e := Rank.sum (ei i) (ea i)
    rep i (M i (assign (eo i) (site i) (e row) j) (e row) (e col))

theorem small_count (ho : Small (fun j : Ask W => B j.1)
    (fun j => Fintype.card ((W j.1).OptionAt j.2))) :
    Small (fun j : Rows (dim I A) => B j.1)
      (fun j => width ei ea site j.1 j.2) := by
  obtain ⟨d,h⟩ := ho
  refine ⟨d,fun j => ?_⟩
  change count (W := W j.1) (site j.1) (Rank.sum (ei j.1) (ea j.1) j.2) ≤ (B j.1 + 2)^d
  cases Rank.sum (ei j.1) (ea j.1) j.2 with
  | inl z => exact h ⟨j.1,site j.1 z⟩
  | inr _ => exact Nat.one_le_pow d (B j.1+2) (by omega)

omit [∀ i, CommRing (K i)] in
theorem small (rep : ∀ i, K i → Bits)
    (hi : Small B (fun i => Fintype.card (I i))) (ha : Small B (fun i => Fintype.card (A i)))
    (ho : Small (fun j : Ask W => B j.1) (fun j => Fintype.card ((W j.1).OptionAt j.2)))
    (hr : Small (fun j : Σ i, K i => B j.1) (fun j => (rep j.1 j.2).length)) :
    Small B (fun i => (table (rep i) (eo i) (ei i) (ea i) (site i) (M i)).length) := by
  have hw := small_count ei ea site ho
  have hn : Small B (dim I A) := (hi.add ha).mono fun _ => Fintype.card_sum.le
  have hb : Small B (fun i => (unary (Fintype.card (A i))).length) := by simpa
  let e := fun i => Rank.sum (ei i) (ea i)
  refine hb.pair (small_grid (values eo ei ea site M rep) hn hw ?_)
  exact hr.reindex (fun c : Cells (width ei ea site) =>
    ⟨c.1.1.1, M c.1.1.1 (assign (eo c.1.1.1) (site c.1.1.1)
      (e c.1.1.1 c.1.1.2) c.1.2) (e c.1.1.1 c.1.1.2) (e c.1.1.1 c.2)⟩)

variable {r : Scalar B x K}

theorem fast_count (d : Leaf.Data r ex eo ei s site t)
    (hn : Fast B x (fun i => unary (dim I A i))) :
    Fast (fun j : Rows (dim I A) => B j.1) (fun j => pair (x j.1) (unary j.2.val))
      (fun j => unary (width ei ea site j.1 j.2)) := by
  let J := Rows (dim I A)
  let π : J → ι := Sigma.fst
  let y := fun j : J => pair (x j.1) (unary j.2.val)
  let z := fun j : J => Rank.sum (ei j.1) (ea j.1) j.2
  have sj : Small (B ∘ π) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex π).mono (fun j => j.2.isLt.le)
  have hy : Fast (B ∘ π) y y := Fast.refl ((hn.1.reindex π).pair sj)
  apply Rank.sumCases (fun j : J => ei j.1) (fun j : J => ea j.1) (z := z)
    (hy.snd.congr fun j => by simp [z]) (hy.fst.trans (d.dim.reindex π))
  · intro κ f a ha hidx
    let u := hy.fst.reindex f
    have own := (u.pair hidx).trans
      (d.owner.reindex (fun k => ⟨(f k).1,a k⟩))
    have opts := (u.pair own).trans
      (d.options.reindex (fun k => ⟨(f k).1,site (f k).1 (a k)⟩))
    apply opts.congr
    intro k
    change unary _ = unary (count (W := W (f k).1) (site (f k).1) (z (f k)))
    rw [ha]; rfl
  · intro κ f c hc _
    apply (Fast.const (hy.1.reindex f) (unary 1)).congr
    intro k
    change unary 1 = unary (count (W := W (f k).1) (site (f k).1) (z (f k)))
    rw [hc]; rfl

end
end Sudoku.Frontier.Offset.Runner.Panel
