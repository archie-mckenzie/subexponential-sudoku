import Sudoku.Offset.OffsetStoreArray

/-! Each outer element can have its own capacity. Variable-sized inner
arrays are stored only for the elements that use them. -/
namespace Sudoku.Frontier.Offset.Runner.Store
open Fintype
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A : ι → Type} [∀ i, Fintype (A i)] {C : ∀ i, A i → Type} [∀ i j, Fintype (C i j)]

def nested {Z : Type} [Fintype Z] {G : Z → Type} [∀ z, Fintype (G z)]
    (e : Leaf.Order Z) (d : ∀ z, Leaf.Order (G z)) (f : ∀ z, G z → Bits) :=
  box e (fun z => box (d z) (f z))

abbrev Ix (C : ∀ i, A i → Type) := Σ i, Σ z, C i z

variable (e : ∀ i, Leaf.Order (A i)) (d : ∀ i j, Leaf.Order (C i j))
  (f : ∀ i j, C i j → Bits)

theorem nestedLen (hn : Small B (fun i => card (A i)))
    (hc : Small (fun j : Σ i, A i => B j.1) (fun j => card (C j.1 j.2)))
    (hf : Small (fun j : Ix C => B j.1) (fun j => (f j.1 j.2.1 j.2.2).length)) :
    Small B (fun i => (nested (e i) (d i) (f i)).length) := by
  refine boxLen e (fun i j => box (d i j) (f i j)) hn ?_
  apply boxLen (fun j : Σ i, A i => d j.1 j.2) (fun j => f j.1 j.2) hc
  exact hf.reindex fun j : Σ v : Σ i, A i, C v.1 v.2 => ⟨j.1.1,j.1.2,j.2⟩

theorem saveNested (hn : Fast B x (fun i => unary (card (A i))))
    (hc : Fast (fun j : Σ i, A i => B j.1)
      (fun j => pair (x j.1) (key (e j.1) j.2)) (fun j => unary (card (C j.1 j.2))))
    (hf : Fast (fun j : Ix C => B j.1)
      (fun j => pair (x j.1) (pair (key (e j.1) j.2.1) (key (d j.1 j.2.1) j.2.2)))
      (fun j => f j.1 j.2.1 j.2.2)) :
    Fast B x (fun i => nested (e i) (d i) (f i)) := by
  refine save e (fun i j => box (d i j) (f i j)) hn ?_
  apply save (fun j : Σ i, A i => d j.1 j.2) (fun j => f j.1 j.2) hc
  let R := Σ v : Σ i, A i, C v.1 v.2
  have a := Fast.refl ((hc.1.reindex (fun j : R => j.1)).pair
    (keyLen (fun j : Σ i, A i => d j.1 j.2) hc.small))
  exact (a.fst.fst.pair (a.fst.snd.pair a.snd)).trans
    (hf.reindex fun j : R => ⟨j.1.1,j.1.2,j.2⟩)

theorem loadNested (hn : Small B (fun i => card (A i)))
    (hc : Small (fun j : Σ i, A i => B j.1) (fun j => card (C j.1 j.2)))
    (hf : Fast B x (fun i => nested (e i) (d i) (f i))) :
    Fast (fun j : Ix C => B j.1)
      (fun j => pair (x j.1) (pair (key (e j.1) j.2.1) (key (d j.1 j.2.1) j.2.2)))
      (fun j => f j.1 j.2.1 j.2.2) := by
  let u : Ix C → Σ i, A i := fun j => ⟨j.1,j.2.1⟩
  let v : Ix C → Σ w : Σ i, A i, C w.1 w.2 := fun j => ⟨u j,j.2.2⟩
  have H := load e (fun i j => box (d i j) (f i j)) hn hf
  have J := load (fun j : Σ i, A i => d j.1 j.2) (fun j => f j.1 j.2) hc H
  have a := Fast.refl ((hf.1.reindex (fun j : Ix C => j.1)).pair
    (((keyLen e hn).reindex u).pair
      ((keyLen (fun j : Σ i, A i => d j.1 j.2) hc).reindex v)))
  exact ((a.fst.pair a.snd.fst).pair a.snd.snd).trans (J.reindex v)

end
end Sudoku.Frontier.Offset.Runner.Store
