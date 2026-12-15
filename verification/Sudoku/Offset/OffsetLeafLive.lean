import Sudoku.Offset.OffsetLeafBase
import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetTest

/-! Live tuples are addressed by a mixed-radix number.  Inactive sites
have radix one, and then only the mandatory default is represented. -/
namespace Sudoku.Frontier.Offset.Leaf
open SimplexCall Finset
open scoped Classical
noncomputable section

variable {W : Pool}

def width (e : Sites W) (s : Finset W.X) (j : Fin (Fintype.card W.X)) : ℕ :=
  if e j ∈ s then Fintype.card (W.OptionAt (e j)) else 1

theorem width_pos (e : Sites W) (s : Finset W.X) (j : Fin (Fintype.card W.X)) :
    0 < width e s j := by
  unfold width
  split
  · exact Fintype.card_pos_iff.mpr ⟨W.base _⟩
  · exact Nat.one_pos

theorem width_total (e : Sites W) (s : Finset W.X) :
    ∏ j, width e s j = (live W s).card := by
  unfold width
  rw [card_live]
  have h := Equiv.prod_comp e (fun j => if j ∈ s then Fintype.card (W.OptionAt j) else 1)
  exact h.trans (by simp)

def encoded (e : Sites W) (o : Options W) (s : Finset W.X) (a : ↥(live W s)) :
    ∀ j, Fin (width e s j) := fun j =>
  ⟨if e j ∈ s then rank (o (e j)) (a.val (e j)) else 0, by
    unfold width
    split
    · exact ((o _).symm _).isLt
    · exact Nat.one_pos⟩

theorem encoded_inj (e : Sites W) (o : Options W) (s : Finset W.X) :
    Function.Injective (encoded e o s) := by
  intro a b h
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ s
  · obtain ⟨j,rfl⟩ := e.surjective z
    have v := congrArg Fin.val (congrFun h j)
    simp only [encoded,ite_eq_left hz,rank] at v
    exact (o _).symm.injective (Fin.ext v)
  · exact ((mem_live W s _).mp a.property z hz).trans
      ((mem_live W s _).mp b.property z hz).symm

def encode (e : Sites W) (o : Options W) (s : Finset W.X) :
    ↥(live W s) ≃ (∀ j, Fin (width e s j)) :=
  Equiv.ofBijective (encoded e o s) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨encoded_inj e o s,?_⟩
    rw [Fintype.card_coe,Fintype.card_pi]
    simp only [Fintype.card_fin,width_total]

def tuple (e : Sites W) (o : Options W) (s : Finset W.X) (a : Pick W) :=
  vec (Fintype.card W.X) (fun j =>
    unary (if e j ∈ s then rank (o (e j)) (a (e j)) else 0))

theorem tuple_eq (e : Sites W) (o : Options W) (s : Finset W.X)
    (p : ∀ j, Fin (width e s j)) :
    vec (Fintype.card W.X) (fun j => unary (p j).val) =
      tuple e o s ((encode e o s).symm p).val := by
  conv => lhs; arg 2; ext j; rw [← (encode e o s).apply_symm_apply p]
  rfl

end
end Sudoku.Frontier.Offset.Leaf
