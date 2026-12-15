import Sudoku.Offset.OffsetRankFast
import Sudoku.Offset.OffsetBorderDefs

/-! Arithmetic indexing for a contraction child. The colour varies
fastest, then the second border, the first border, and the selected
interpolation node. -/
namespace Sudoku.Frontier.Offset.Border

def childOrder {X Y : Type} [Fintype X] [Fintype Y] (n : ℕ)
    (e : Rank.Enum X) (f : Rank.Enum Y) : Rank.Enum (Fin n × X × Y × Bool) :=
  Rank.prod (Rank.fin n) (Rank.prod e (Rank.prod f Rank.bool))

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  {n : ι → ℕ} (e : ∀ i, Rank.Enum (X i)) (f : ∀ i, Rank.Enum (Y i))

theorem child_card (hn : Fast B x (fun i => unary (n i)))
    (hx : Fast B x (fun i => unary (Fintype.card (X i))))
    (hy : Fast B x (fun i => unary (Fintype.card (Y i)))) :
    Fast B x (fun i => unary (Fintype.card (Fin (n i) × X i × Y i × Bool))) := by
  have hu := hn.congr (z := fun i => unary (Fintype.card (Fin (n i))))
    (fun i => by rw [Fintype.card_fin])
  exact Rank.prod_card hu
    (Rank.prod_card hx (Rank.prod_card hy (Fast.const hn.1 (unary (Fintype.card Bool)))))

theorem child_decode (j : ∀ i, Fin (n i) × X i × Y i × Bool)
    (hx : Fast B x (fun i => unary (Fintype.card (X i))))
    (hy : Fast B x (fun i => unary (Fintype.card (Y i))))
    (hj : Fast B x (fun i => unary ((childOrder (n i) (e i) (f i)).symm (j i)).val)) :
    Fast B x (fun i => unary (j i).1.val) ∧
    Fast B x (fun i => unary ((e i).symm (j i).2.1).val) ∧
    Fast B x (fun i => unary ((f i).symm (j i).2.2.1).val) ∧
    Fast B x (fun i => [(j i).2.2.2]) := by
  let g := fun i => Rank.prod (f i) Rank.bool
  let h := fun i => Rank.prod (e i) (g i)
  have hb : Fast B x (fun _ => unary (Fintype.card Bool)) := Fast.const hx.1 _
  have hg := Rank.prod_card hy hb
  have hh := Rank.prod_card hx hg
  let q := fun i => Rank.fin (n i)
  have a := Rank.snd q h (u := j) hj hh
  have b := Rank.snd e g (u := fun i => (j i).2) a hg
  exact ⟨Rank.fst q h (u := j) hj hh,
    Rank.fst e g (u := fun i => (j i).2) a hg,
    Rank.fst f (fun _ => Rank.bool) (u := fun i => (j i).2.2) b hb,
    Rank.bool_decode (v := fun i => (j i).2.2.2)
      (Rank.snd f (fun _ => Rank.bool) (u := fun i => (j i).2.2) b hb)⟩

theorem child_encode {j : ∀ i, Fin (n i)} {p : ∀ i, X i} {q : ∀ i, Y i} {b : ι → Bool}
    (hx : Fast B x (fun i => unary (Fintype.card (X i))))
    (hy : Fast B x (fun i => unary (Fintype.card (Y i))))
    (hj : Fast B x (fun i => unary (j i).val))
    (hp : Fast B x (fun i => unary ((e i).symm (p i)).val))
    (hq : Fast B x (fun i => unary ((f i).symm (q i)).val))
    (hb : Fast B x (fun i => [b i])) :
    Fast B x (fun i => unary ((childOrder (n i) (e i) (f i)).symm (j i,p i,q i,b i)).val) := by
  let g := fun i => Rank.prod (f i) Rank.bool
  let h := fun i => Rank.prod (e i) (g i)
  have hu : Fast B x (fun _ => unary (Fintype.card Bool)) := Fast.const hx.1 _
  have hg := Rank.prod_card hy hu
  have hh := Rank.prod_card hx hg
  have t := Rank.pair f (fun _ => Rank.bool) (v := q) (w := b) hq (Rank.bool_encode hb) hu
  have z := Rank.pair e g (v := p) (w := fun i => (q i,b i)) hp t hg
  exact Rank.pair (fun i => Rank.fin (n i)) h (v := j) (w := fun i => (p i,q i,b i)) hj z hh

end Sudoku.Frontier.Offset.Border
