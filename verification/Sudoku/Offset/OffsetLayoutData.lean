import Sudoku.Offset.OffsetLayoutTables
import Sudoku.Offset.OffsetKernelBase
import Sudoku.Offset.OffsetWordEquiv
import Sudoku.Offset.SimplexOffsetPrepared

/-! The four uniformly constructed tables for the placement layout. The
target order concatenates ordinary cells and dummy positions. -/
namespace Sudoku.Frontier.Offset.Layout
open SimplexOffset SimplexOffsetBits Finset
variable {ι : Type} {b p u K D H : ι → ℕ} {A : ι → Type} [∀ i, DecidableEq (A i)]
  {T : ι → ℕ} {x : ι → Bits}

abbrev Rows (b p : ℕ) := Cell b ⊕ Fin p

structure Tables (T : ι → ℕ) (x : ι → Bits)
    (d : ∀ i, Routing (Rows (b i) (p i)) (A i) (u i) (K i) (D i) (H i)) : Prop where
  owner : Fast T x (fun i => vec (b i^4+p i) (fun j =>
    unary ((Kernel.wordEquiv (u i)).symm ((d i).owner ((idx (b i) (p i)).symm j))).val))
  owners : Fast T x (fun i => vec (b i^4+p i) (fun j => vec (2^u i) (fun k =>
    [decide (Kernel.wordEquiv (u i) k ∈ (d i).owners ((idx (b i) (p i)).symm j))])))
  position : Fast T x (fun i => vec (b i^4+p i) (fun j =>
    let f := (d i).f ((idx (b i) (p i)).symm j)
    pair (unary ((d i).code f.1.1).val) (pair (unary f.1.2.val) (unary f.2.val))))
  coord : Fast T x (fun i => vec (b i^4+p i) (fun j =>
    Kernel.word ((d i).f ((idx (b i) (p i)).symm j)).1.1.1))
  token : ∀ i (r : SimplexOffsetPacking.Request (d i).owners),
    ((d i).packet r).2.2.val =
    (univ.filter fun j : Fin (b i^4+p i) => j.val < (idx (b i) (p i) r.1).val ∧
      r.2.val ∈ (d i).owners ((idx (b i) (p i)).symm j) ∧
        ((d i).f ((idx (b i) (p i)).symm j)).1 = ((d i).f r.1).1).card

theorem Tables.reindex {κ : Type}
    {d : ∀ i, Routing (Rows (b i) (p i)) (A i) (u i) (K i) (D i) (H i)}
    (z : Tables T x d) (f : κ → ι) :
    Tables (T ∘ f) (x ∘ f) (fun i => d (f i)) :=
  ⟨z.owner.reindex f, z.owners.reindex f, z.position.reindex f, z.coord.reindex f,
    fun i => z.token (f i)⟩

theorem Tables.change {y : ι → Bits}
    {d : ∀ i, Routing (Rows (b i) (p i)) (A i) (u i) (K i) (D i) (H i)}
    (z : Tables T x d) (h : Fast T y x) :
    Tables T y d :=
  ⟨h.trans z.owner, h.trans z.owners, h.trans z.position, h.trans z.coord, z.token⟩
variable {h S J : ι → ℕ}

structure Extended (T : ι → ℕ) (x : ι → Bits)
    (d : ∀ i, Routing (Rows (b i) (p i)) (SimplexTaperShellPoly.Key (h i) (S i) (J i))
      (u i) (K i) (D i) (H i)) : Prop extends Tables T x d where
  slots : Fast T x (fun i => vec (b i^4+p i) (fun j =>
    Kernel.slot ((d i).f ((idx (b i) (p i)).symm j)).1.1))

variable {d : ∀ i, Routing (Rows (b i) (p i)) (SimplexTaperShellPoly.Key (h i) (S i) (J i))
  (u i) (K i) (D i) (H i)}

theorem Extended.reindex {κ : Type} (z : Extended T x d) (f : κ → ι) :
    Extended (T ∘ f) (x ∘ f) (fun i => d (f i)) :=
  ⟨z.toTables.reindex f, z.slots.reindex f⟩

theorem Extended.change {y : ι → Bits} (z : Extended T x d) (h : Fast T y x) :
    Extended T y d :=
  ⟨z.toTables.change h, h.trans z.slots⟩

end Sudoku.Frontier.Offset.Layout
