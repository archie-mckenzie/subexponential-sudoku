import Sudoku.Offset.OffsetStoreNested

/-! The rectangular packet array is the constant-width case of the
dependent row layout. Its logical queries use ordinary pairs. -/
namespace Sudoku.Frontier.Offset.Runner.Store
open Fintype

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (e : ∀ i, Leaf.Order (X i)) (d : ∀ i, Leaf.Order (Y i)) (g : ∀ i, X i → Y i → Bits)

abbrev input2 (x : ι → Bits) (e : ∀ i, Leaf.Order (X i)) (d : ∀ i, Leaf.Order (Y i))
    (p : Σ i, X i × Y i) :=
  pair (x p.1) (pair (key (e p.1) p.2.1) (key (d p.1) p.2.2))

theorem save2 (hn : Fast B x (fun i => unary (card (X i))))
    (hm : Fast B x (fun i => unary (card (Y i))))
    (ht : Fast (fun p : Σ i, X i × Y i => B p.1) (input2 x e d) (fun p => g p.1 p.2.1 p.2.2)) :
    Fast B x (fun i => box (e i) fun j => box (d i) (g i j)) := by
  have r := Fast.refl ((hn.1.reindex Sigma.fst).pair (keyLen e hn.small))
  exact saveNested (C := fun i _ => Y i) e (fun i _ => d i) g hn
    (r.fst.trans (hm.reindex Sigma.fst))
    (ht.reindex fun p : Ix (fun i (_ : X i) => Y i) => ⟨p.1,p.2.1,p.2.2⟩)

theorem load2 (hn : Small B (fun i => card (X i)))
    (hm : Small B (fun i => card (Y i)))
    (ht : Fast B x (fun i => box (e i) fun j => box (d i) (g i j))) :
    Fast (fun p : Σ i, X i × Y i => B p.1) (input2 x e d) (fun p => g p.1 p.2.1 p.2.2) :=
  (loadNested (C := fun i _ => Y i) e (fun i _ => d i) g hn (hm.reindex Sigma.fst) ht).reindex
    fun p : Σ i, X i × Y i => ⟨p.1,p.2.1,p.2.2⟩

end Sudoku.Frontier.Offset.Runner.Store
