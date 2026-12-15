import Sudoku.Offset.OffsetTowerFlat
import Sudoku.Offset.OffsetTowerTree

/-! The nested coefficient vectors use precisely the same words as
the mixed-radix table, regrouped one digit at a time. -/
namespace Sudoku.Frontier.Offset.Tower
open SimplexModArrays
attribute [local instance] SimplexModArrays.Tower.ring
noncomputable section

variable {K : Type} [CommRing K] (M : Machine K) (r : K → Bits)

def rep : (hs : List ℕ) → (tower M hs).scalar → Bits
  | [], z => r z
  | h::hs, z => vec h (fun i => rep hs (SimplexJetArrays.pack
      (K:=(tower M hs).scalar) (H:=h) z i))

def words (hs : List ℕ) (z : (tower M hs).scalar) (q : ℕ) :=
  if h : q < hs.prod then r (pack M hs z ⟨q,h⟩) else []

theorem rep_nil (z : K) : rep M r [] z = r z := rfl

theorem rep_cons (h : ℕ) (hs : List ℕ) (z : (tower M (h::hs)).scalar) :
    rep M r (h::hs) z = vec h (fun i => rep M r hs (SimplexJetArrays.pack
      (K:=(tower M hs).scalar) (H:=h) z i)) := rfl

theorem words_fin (hs : List ℕ) (z : (tower M hs).scalar) (j : Fin hs.prod) :
    words M r hs z j.val = r (pack M hs z j) := by
  rw [words,dite_eq_left j.isLt]

theorem tree_eq_rep (hs : List ℕ) (f : ℕ → Bits) (q m : ℕ) (z : (tower M hs).scalar)
    (hf : ∀ j : Fin hs.prod, f (q+m*j.val) = r (pack M hs z j)) :
    tree hs f q m = rep M r hs z := by
  induction hs generalizing q m with
  | nil =>
    rewrite [tree]
    have ht := hf ⟨0,by decide⟩
    simp only [Nat.mul_zero,Nat.add_zero] at ht
    exact ht
  | cons h hs ih =>
    rw [rep_cons,tree]
    apply congrArg (vec h)
    funext i
    apply ih
    intro j
    have hx : i.val + h*j.val < (h::hs).prod := by
      rw [List.prod_cons]
      calc
        _ < h + h*j.val := Nat.add_lt_add_right i.isLt _
        _ = h*(j.val+1) := by rw [Nat.mul_succ,Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_left h j.isLt
    let p : Fin (h::hs).prod := ⟨i.val + h*j.val,hx⟩
    rw [show q + m*i.val + m*h*j.val = q+m*p.val by simp [p,Nat.mul_add,Nat.mul_assoc,
      Nat.add_assoc],hf,pack_pair M p z i j rfl]

theorem rep_eq (hs : List ℕ) (z : (tower M hs).scalar) :
    rep M r hs z = tree hs (words M r hs z) 0 1 := by
  symm
  apply tree_eq_rep
  intro j
  rw [Nat.one_mul, Nat.zero_add, words_fin]

end
end Sudoku.Frontier.Offset.Tower
