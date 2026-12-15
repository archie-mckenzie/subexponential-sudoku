import Sudoku.Offset.OffsetIter
import Sudoku.Offset.OffsetNat

/-! A bounded table of variable-length outputs is obtained by appending to a
running accumulator. Both the input to the step program and the accumulator
have polynomial length, uniformly over the input and the table index. -/
namespace Sudoku.Frontier.Offset.Fast
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}

private theorem partial_length (f : ℕ → Bits) (N C : ℕ)
    (h : ∀ j < N, (f j).length ≤ C) :
    ((List.range N).flatMap f).length ≤ N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h N (by omega))

theorem tab (f : ι → ℕ → Bits) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => f j.1 j.2.val)) :
    Fast B x (fun i => (List.range (n i)).flatMap (f i)) := by
  let s i k := (List.range k).flatMap (f i)
  refine iter s hn (const hn.1 []) ?_
  let I := Σ i, Fin (n i)
  let π : I → ι := fun j => j.1
  let c : I → Bits := fun j => Offset.pair (x j.1) (Offset.pair (unary j.2.val) (s j.1 j.2.val))
  have hj : Small (B ∘ π) (fun j => j.2.val) :=
    (hn.small.reindex π).mono (fun j => j.2.isLt.le)
  have hs : Small (B ∘ π) (fun j => (s j.1 j.2.val).length) := by
    obtain ⟨d,hd⟩ := hf.length
    apply (hj.mul (((Small.base (B ∘ π)).add (.const _ 2)).pow d)).mono
    intro j
    exact partial_length _ _ _ fun a ha => hd ⟨j.1, a, ha.trans j.2.isLt⟩
  have h : Fast (B ∘ π) c c := by
    apply refl
    simp only [c, pair_length, unary_length]
    have hx := hn.1.reindex π
    exact ((hx.add (.const _ 1)).add hx).add (((hj.add (.const _ 1)).add hj).add hs)
  have hbody := (h.fst.pair h.snd.fst).trans hf
  exact (h.snd.snd.cat hbody).congr fun j => by
    simp only [s, List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem range_as_finRange (m : ℕ) :
    List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro j hj h
  simp

theorem tabFin (f : ∀ i, Fin (n i) → Bits) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => f j.1 j.2)) :
    Fast B x (fun i => (List.finRange (n i)).flatMap (f i)) := by
  let g i j := if h : j < n i then f i ⟨j,h⟩ else []
  apply (tab g hn (hf.congr (fun j => by simp [g]))).congr
  intro i
  rw [range_as_finRange, List.flatMap_map]
  simp [g]

private theorem pulses {α : Type} (p : α → Bool) (l : List α) :
    l.flatMap (fun j => if p j then [true] else []) =
      unary (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, ih, unary, List.replicate_succ]

private theorem pulse {f : ι → Bool} (h : Fast B x (fun i => [f i])) :
    Fast B x (fun i => if f i then [true] else []) :=
  (h.expr (.ifHead (.arg 0) (.lit [true]) (.lit []))).congr fun i => by
    simp [DigitWireLang.Expr.eval]

theorem count (f : ι → ℕ → Bool) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => [f j.1 j.2.val])) :
    Fast B x (fun i => unary ((List.range (n i)).filter (f i)).length) :=
  (tab (fun i j => if f i j then [true] else []) hn (pulse hf)).congr fun _ => pulses _ _

theorem all (f : ι → ℕ → Bool) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => [f j.1 j.2.val])) :
    Fast B x (fun i => [(List.range (n i)).all (f i)]) := by
  apply ((count f hn hf).natEq hn).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [List.length_range, decide_eq_true_eq, List.all_eq_true] using
    (List.length_filter_eq_length_iff (l := List.range (n i)) (p := f i))

theorem any (f : ι → ℕ → Bool) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => [f j.1 j.2.val])) :
    Fast B x (fun i => [(List.range (n i)).any (f i)]) := by
  apply ((const hn.1 (unary 0)).lt (count f hn hf)).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.length_filter_pos_iff, List.any_eq_true]

private theorem countFinList (f : ∀ i, Fin (n i) → Bool) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => [f j.1 j.2])) :
    Fast B x (fun i => unary ((List.finRange (n i)).filter (f i)).length) :=
  (tabFin (fun i j => if f i j then [true] else []) hn (pulse hf)).congr fun _ => pulses _ _

theorem countFin (f : ∀ i, Fin (n i) → Bool) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => [f j.1 j.2])) :
    Fast B x (fun i => unary (Finset.univ.filter (fun j => f i j = true)).card) := by
  apply (countFinList f hn hf).congr
  intro i
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (n i)).filter (f i)),
    List.toFinset_filter, List.toFinset_finRange]

theorem allFin (f : ∀ i, Fin (n i) → Bool) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => [f j.1 j.2])) :
    Fast B x (fun i => [decide (∀ j, f i j = true)]) := by
  apply ((countFinList f hn hf).natEq hn).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa using (List.length_filter_eq_length_iff (l := List.finRange (n i)) (p := f i))

theorem anyFin (f : ∀ i, Fin (n i) → Bool) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => [f j.1 j.2])) :
    Fast B x (fun i => [decide (∃ j, f i j = true)]) := by
  apply ((const hn.1 (unary 0)).lt (countFinList f hn hf)).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.length_filter_pos_iff]

end Sudoku.Frontier.Offset.Fast
