import Sudoku.Offset.OffsetBorderColorsRaw

/-! Access a balanced pair by a consecutive rank. Tabulating the index
of each surviving word makes the rank lookup a scan of stored frames. -/
namespace Sudoku.Frontier.Offset.BorderColors
open SimplexColorPair Fintype
open scoped Classical
noncomputable section

private theorem keep {α : Type} (p : α → Bool) (f : α → Bits) (l : List α) :
    l.flatMap (fun a => if p a then f a else []) = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

private theorem as_vec {α : Type} (f : α → Bits) (l : List α) :
    l.flatMap (fun a => pair (f a) []) = vec l.length (fun j => f (l.get j)) := by
  have e := List.ofFn_get l
  rw [List.ofFn_eq_map] at e
  conv_lhs => rhs; rw [← e]
  rw [List.flatMap_map]
  rfl

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (e : ∀ i, Fin (card (A i)) ≃ A i)
    (h : Fast B x (fun i => unary (card (A i))))
    (s : Small B (fun i => card (Pair (A i))))

include e h s

private theorem batch :
    Fast (fun j : Σ i, Fin (bound (card (A i))) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => [good (e j.1) j.2]) := by
  let π := fun j : Σ i, Fin (bound (card (A i))) => j.1
  have b := boundFast e h s
  have u := Fast.refl ((b.1.reindex π).pair
    (y := fun j => unary j.2.val)
    ((b.small.reindex π).mono fun j => (unary_length _).le.trans j.2.isLt.le))
  exact goodFast (A := fun j => A (π j)) (fun j => e j.1) (u.fst.trans (h.reindex π))
    (s.reindex π) (p := fun j => j.2) u.snd

theorem count : Fast B x (fun i => unary (card (Pair (A i)))) := by
  refine (Fast.countFin (fun i => good (e i)) (boundFast e h s) (batch e h s)).congr fun i => ?_
  rw [← length (e i), codes,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter, List.toFinset_finRange]

private theorem table :
    Fast B x (fun i => vec (codes (e i)).length (fun j => unary ((codes (e i)).get j).val)) := by
  have g := batch e h s
  have idg := Fast.refl g.1
  let f := fun i (j : Fin (bound (card (A i)))) =>
    if good (e i) j then pair (unary j.val) [] else []
  refine (Fast.tabFin f (boundFast e h s)
    (g.cond (idg.snd.pair (Fast.const g.1 [])) (Fast.const g.1 []))).congr fun i => ?_
  rw [← as_vec (fun a : Fin (bound (card (A i))) => unary a.val) (codes (e i))]
  exact keep (good (e i)) (fun a => pair (unary a.val) []) _

variable {p : ∀ i, Fin (card (Pair (A i)))} (hp : Fast B x (fun i => unary (p i).val))
include hp

theorem selected : Fast B x (fun i => unary (index (e i) (p i)).val) :=
  (table e h s).get (j := fun i => Fin.cast (length (e i)).symm (p i)) hp

theorem row :
    Fast B x (fun i => List.ofFn (fun j => (enum (e i) (p i)).1.1 (e i j))) :=
  word e h s (k := fun i => (finProdFinEquiv.symm (index (e i) (p i))).1)
    ((selected e h s hp).div (power e h s))

theorem col :
    Fast B x (fun i => List.ofFn (fun j => (enum (e i) (p i)).1.2 (e i j))) :=
  word e h s (k := fun i => (finProdFinEquiv.symm (index (e i) (p i))).2)
    ((selected e h s hp).mod (power e h s))

end
end Sudoku.Frontier.Offset.BorderColors
