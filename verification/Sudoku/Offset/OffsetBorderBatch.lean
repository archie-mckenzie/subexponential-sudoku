import Sudoku.Offset.OffsetBorderEnum
import Sudoku.Offset.OffsetBorderStep
import Sudoku.Offset.OffsetBorderColors
import Sudoku.Offset.OffsetRankSub

/-! For each surviving direction set, enumerate the balanced colorings of
the resulting border. Each output retains both words and the exact set. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexColorPair
open scoped Classical
noncomputable section

section One
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  (ea : Rank.Enum A) (ed : Rank.Enum D) (d : D → ℕ) (H : ℕ)

def encode (q : Term A d H) : Bits :=
  let e := aux ea ed q.1.val
  Offset.pair (bitmap ed q.1.val)
    (Offset.pair (List.ofFn (q.2.1.1 ∘ e)) (List.ofFn (q.2.1.2 ∘ e)))

def part (t : Allowed d H) : List (Term A d H) :=
  List.ofFn fun j => Sigma.mk t (colors ea ed d H t j)

theorem bound (t : Allowed d H) :
    Fintype.card (Pair (A ⊕ ↥t.val)) ≤ Fintype.card (Term A d H) :=
  Fintype.card_le_of_injective (fun p => (⟨t,p⟩ : Term A d H))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
end One

theorem sheet_ofFn {U : Type} {n : ℕ} (e : U → Bits) (f : Fin n → U) :
    sheet e (List.ofFn f) = Offset.pair (unary n) (vec n fun j => e (f j)) := by
  rw [sheet,List.length_ofFn,rows,List.ofFn_eq_map,List.flatMap_map]
  rfl

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A D : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (ea : ∀ i, Rank.Enum (A i)) (ed : ∀ i, Rank.Enum (D i))
  (d : ∀ i, D i → ℕ) (H : ι → ℕ)
  (ha : Fast B x (fun i => unary (Fintype.card (A i))))
  (hs : Small B (fun i => Fintype.card (Term (A i) (d i) (H i))))

include ha hs in
theorem table (t : ∀ i, Allowed (d i) (H i))
    (ht : Fast B x (fun i => bitmap (ed i) (t i).val)) :
    Fast B x (fun i => sheet (encode (ea i) (ed i) (d i) (H i))
      (part (ea i) (ed i) (d i) (H i) (t i))) := by
  let Z := fun i => A i ⊕ ↥(t i).val
  let u := fun i => aux (ea i) (ed i) (t i).val
  have hz := Rank.sum_card ha (Rank.sub_card ed (fun i => (t i).val) ht)
  have sz := hs.mono (fun i => bound (A := A i) (d i) (H i) (t i))
  have n := BorderColors.count u hz sz
  let J := Σ i, Fin (Fintype.card (Pair (Z i)))
  let π : J → ι := Sigma.fst
  have z := below n
  have a := z.fst.trans (hz.reindex π)
  have r := BorderColors.row (A := fun j : J => Z (π j)) (fun j => u j.1) a
    (sz.reindex π) (p := fun j => j.2) z.snd
  have c := BorderColors.col (A := fun j : J => Z (π j)) (fun j => u j.1) a
    (sz.reindex π) (p := fun j => j.2) z.snd
  have v := (z.fst.trans (ht.reindex π)).pair (r.pair c)
  let out := fun i j => encode (ea i) (ed i) (d i) (H i)
    ⟨t i, colors (ea i) (ed i) (d i) (H i) (t i) j⟩
  exact (n.pair (Fast.vec out n v)).congr (fun i => (sheet_ofFn _ _).symm)
end
end Sudoku.Frontier.Offset.Border
