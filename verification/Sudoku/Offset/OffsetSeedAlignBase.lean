import Sudoku.Offset.OffsetLeafBase
import Sudoku.Offset.OffsetKernelSlotKey
import Sudoku.Offset.OffsetBorderMatchBase
import Sudoku.Offset.SimplexCallRoot

/-! Root columns are ordered by occurrence within each owner class.
The earlier rows of the same owner determine both the tag and the key.
This permutation is fixed before any catalogue options are selected. -/
namespace Sudoku.Frontier.Offset.Seed.Align
open Finset SimplexTaperPacket
open SimplexTaperShellPoly (Key)
open SimplexTaperPacketNative (column)
open scoped Classical
noncomputable section

section Classes
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] [Nonempty X] [DecidableEq X]
    (layout : I ≃ X × Y) (site : I → X) {n : ℕ}
    (balance : ∀ x, (univ.filter fun i => site i = x).card = n)

include layout balance in
private theorem uniform (x : X) : Fintype.card {i // site i = x} = Fintype.card Y := by
  have hc (w : X) : Fintype.card {i // site i = w} = n := by
    simpa only [Fintype.card_subtype] using balance w
  rw [hc]
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := X))
  calc
    _ = Fintype.card (Σ w, {i // site i = w}) := by simp [Fintype.card_sigma,hc]
    _ = Fintype.card I := Fintype.card_congr (Equiv.sigmaFiberEquiv site)
    _ = _ := (Fintype.card_congr layout).trans (Fintype.card_prod _ _)

private def number (ei : Leaf.Order I) (x : X) :
    {i // site i = x} ≃ Fin (Fintype.card Y) :=
  let test := fun i => decide (site i = x)
  let cast : {i // site i = x} ≃ SimplexBlockSplit.Fiber test true :=
    (Equiv.refl I).subtypeEquiv fun i => by simp [test]
  (cast.trans (Border.fiber ei test true).symm).trans
    (finCongr ((Fintype.card_congr cast).symm.trans (uniform layout site balance x)))

private def reorder (ei : Leaf.Order I) (ey : Leaf.Order Y) : I ≃ X × Y :=
  (Equiv.sigmaFiberEquiv site).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun x => (number layout site balance ei x).trans ey))

end Classes

variable {b u h S J K B H : ℕ} {P : Type} [Fintype P] {E : Finset (Candidate b)}
    {d : SimplexOffset.Routing (Cell b ⊕ P) (Key h S J) u K B H}
    (prep : d.Prepared E) (ei : Leaf.Order (Cell b ⊕ P)) (ef : Leaf.Order (Fin K × Fin B))

private def layout : (Cell b ⊕ P) ≃ Word u × ((Fin K × Fin B) × Key h S J) :=
  (Equiv.ofBijective d.f ⟨d.f.injective,prep.full⟩).trans
    { toFun := fun x => (x.1.1.1,(x.1.2,x.2),x.1.1.2)
      invFun := fun y => (((y.1,y.2.2),y.2.1.1),y.2.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def perm : Equiv.Perm (Cell b ⊕ P) :=
  (reorder (layout prep) d.owner prep.balanced ei
    (Kernel.Domain.productEnum ef (Kernel.keyEquiv h S J))).trans (layout prep).symm

theorem bij : Function.Bijective (column d ∘ perm prep ei ef) := by
  refine Function.Bijective.comp ⟨SimplexTaperPacketNative.column_injective d, ?_⟩
    (perm prep ei ef).bijective
  rintro ⟨q,x,a⟩
  obtain ⟨i,hi⟩ := (layout prep).surjective (x,q,a)
  exact ⟨i,congrArg (fun y : Word u × ((Fin K × Fin B) × Key h S J) => (y.2.1,y.1,y.2.2)) hi⟩

def position (i : Cell b ⊕ P) : Fin (Fintype.card ((Fin K × Fin B) × Key h S J)) :=
  number (layout prep) d.owner prep.balanced ei (d.owner i) ⟨i,rfl⟩

theorem position_val (i : Cell b ⊕ P) :
    (position prep ei i).val =
      Border.prior ei (fun a => decide (d.owner a = d.owner i)) true (Leaf.rank ei i) := rfl

theorem column_perm (i : Cell b ⊕ P) :
    column d (perm prep ei ef i) =
      let z := Kernel.Domain.productEnum ef (Kernel.keyEquiv h S J) (position prep ei i)
      (z.1,d.owner i,z.2) := by
  have he : layout prep (perm prep ei ef i) =
      reorder (layout prep) d.owner prep.balanced ei
        (Kernel.Domain.productEnum ef (Kernel.keyEquiv h S J)) i :=
    (layout prep).apply_symm_apply _
  exact congrArg (fun y : Word u × ((Fin K × Fin B) × Key h S J) => (y.2.1,y.1,y.2.2)) he

theorem cols (i : Cell b ⊕ P) : (column d (perm prep ei ef i)).2.1 = d.owner i := by
  rw [column_perm]

end
end Sudoku.Frontier.Offset.Seed.Align
