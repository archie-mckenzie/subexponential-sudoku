import Sudoku.Offset.OffsetBorderBatch
import Sudoku.Offset.OffsetBorderSweep

/-! The bit program enumerates the budget-feasible sets of directions,
then the balanced auxiliary colorings for each of those sets. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexColorPair
open scoped Classical
noncomputable section

private theorem sheet_map {A R : Type} (g : R → Bits) (l : List A) (f : A → R) :
    sheet (fun a => g (f a)) l = sheet g (l.map f) := by
  simp only [sheet,List.length_map,rows,List.flatMap_map]

private theorem sheet_sets {D : Type} [Fintype D] [DecidableEq D]
    (ed : Rank.Enum D) (d : D → ℕ) (H : ℕ) :
    sheet (fun t => record ed d t.val) (allSets ed d H) =
      sheet (record ed d) (stage ed d H (Fintype.card D)) := by
  rw [sheet_map (record ed d) _ Subtype.val]
  simp only [allSets,List.map_map]
  exact congrArg (sheet (record ed d)) (List.attach_map_subtype_val _)

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A D : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (ea : ∀ i, Rank.Enum (A i)) (ed : ∀ i, Rank.Enum (D i))
  (d : ∀ i, D i → ℕ) (H : ι → ℕ)
  (ha : Fast B x (fun i => unary (Fintype.card (A i))))
  (hn : Fast B x (fun i => unary (Fintype.card (D i))))
  (hh : Fast B x (fun i => unary (H i)))
  (hd : Fast (fun j : Σ i, Fin (Fintype.card (D i)) => B j.1)
    (fun j => Offset.pair (x j.1) (unary j.2.val))
    (fun j => unary (d j.1 (ed j.1 j.2))))
  (hs : Small B (fun i => Fintype.card (Term (A i) (d i) (H i))))

private theorem cast_le {Z : Type} (u v : Fintype Z) :
    @Fintype.card Z u ≤ @Fintype.card Z v := by
  rw [Subsingleton.elim u v]

omit [∀ i, DecidableEq (A i)] in
include hn hh hd in
private theorem sweep_for (A : ι → Type) [∀ i, Fintype (A i)]
    (t : ∀ i, Fintype (Term (A i) (d i) (H i)))
    (small : Small B (fun i => @Fintype.card (Term (A i) (d i) (H i)) (t i))) :
    Fast B x (fun i => sheet (record (ed i) (d i))
      (stage (ed i) (d i) (H i) (Fintype.card (D i)))) := by
  apply sweep ed d H A hn hh hd
  apply small.mono
  intro i
  exact cast_le _ (t i)

set_option maxHeartbeats 1200000 in
include ha hn hh hd hs in
theorem list_fast :
    Fast B x (fun i => sheet (encode (ea i) (ed i) (d i) (H i))
      (build (ea i) (ed i) (d i) (H i))) := by
  let l := fun i => allSets (ed i) (d i) (H i)
  let f := fun i (t : Allowed (d i) (H i)) => record (ed i) (d i) t.val
  have w : Fast B x (fun i => sheet (f i) (l i)) := by
    have a := sweep_for ed d H hn hh hd A (fun i => (inferInstance : Fintype (Term (A i) (d i) (H i)))) hs
    exact a.congr fun i => (sheet_sets _ _ _).symm
  let J := Σ i, Fin (l i).length
  let π : J → ι := Sigma.fst
  let q := fun j : J => (l j.1).get j.2
  have z := below (n := fun i => (l i).length) w.fst
  have g : Fast (B ∘ π) (fun j => pair (x j.1) (unary j.2.val)) (fun j => f j.1 (q j)) :=
    sheet_get (A := fun j : J => Allowed (d j.1) (H j.1))
      (l := fun j => l j.1) (e := fun j => f j.1) (z.fst.trans (w.reindex π))
      (j := fun j => j.2) z.snd
  have inp := Fast.refl ((w.1.reindex π).pair g.length)
  have t := table (ι := J) (D := fun j : J => D j.1) (A := fun j : J => A j.1)
    (B := B ∘ π) (x := fun j : J => pair (x j.1) (f j.1 (q j)))
    (fun j => ea j.1) (fun j => ed j.1) (fun j => d j.1) (fun j => H j.1)
    (inp.fst.trans (ha.reindex π)) (hs.reindex π) q inp.snd.snd
  exact expand (A := fun i => Allowed (d i) (H i)) (e := f) (l := l)
    (R := fun i => Term (A i) (d i) (H i)) w
    (fun i => encode (ea i) (ed i) (d i) (H i))
    (fun i => part (ea i) (ed i) (d i) (H i)) t

include ha hn hh hd hs in
theorem full :
    Fast B x (fun i => Offset.pair (unary (Fintype.card (Term (A i) (d i) (H i))))
      (vec (Fintype.card (Term (A i) (d i) (H i))) (fun j =>
        encode (ea i) (ed i) (d i) (H i) (order (ea i) (ed i) (d i) (H i) j)))) := by
  apply (list_fast ea ed d H ha hn hh hd hs).congr
  intro i
  rw [← order_eq,sheet_ofFn]

include ea ed ha hn hh hd hs in
theorem count : Fast B x (fun i => unary (Fintype.card (Term (A i) (d i) (H i)))) :=
  (full ea ed d H ha hn hh hd hs).fst

include ha hn hh hd hs in
theorem access (q : ∀ i, Term (A i) (d i) (H i))
    (hq : Fast B x (fun i => unary ((order (ea i) (ed i) (d i) (H i)).symm (q i)).val)) :
    Fast B x (fun i => bitmap (ed i) (q i).1.val) ∧
    Fast B x (fun i => List.ofFn ((q i).2.1.1 ∘ aux (ea i) (ed i) (q i).1.val)) ∧
    Fast B x (fun i => List.ofFn ((q i).2.1.2 ∘ aux (ea i) (ed i) (q i).1.val)) := by
  have w := (full ea ed d H ha hn hh hd hs).snd.get
    (j := fun i => (order (ea i) (ed i) (d i) (H i)).symm (q i)) hq
  have a : Fast B x (fun i => encode (ea i) (ed i) (d i) (H i) (q i)) :=
    w.congr fun i => congrArg (encode (ea i) (ed i) (d i) (H i))
      (Equiv.apply_symm_apply _ _)
  exact ⟨a.fst,a.snd.fst,a.snd.snd⟩
end
end Sudoku.Frontier.Offset.Border
