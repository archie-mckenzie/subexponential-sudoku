import Sudoku.Offset.OffsetBorderMatchBase
import Mathlib.Logic.Equiv.Fin.Basic

/-! Concrete numberings for variable finite index sets. The left summand
precedes the right one. The second factor varies fastest in products.
A finite subset inherits the order of its ambient enumeration. -/
namespace Sudoku.Frontier.Offset.Rank

abbrev Enum (A : Type) [Fintype A] := Fin (Fintype.card A) ≃ A

def fin (n : ℕ) : Enum (Fin n) := finCongr (Fintype.card_fin n)
def bool : Enum Bool := (finCongr Fintype.card_bool).trans finTwoEquiv

@[simp] theorem fin_val {n : ℕ} (v : Fin n) : ((fin n).symm v).val = v.val := rfl

@[simp] theorem bool_val (v : Bool) : (bool.symm v).val = v.toNat := by
  cases v <;> rfl

variable {A C : Type} [Fintype A] [Fintype C] (e : Enum A) (f : Enum C)

def sum : Enum (A ⊕ C) :=
  (finCongr Fintype.card_sum).trans (finSumFinEquiv.symm.trans (e.sumCongr f))

@[simp] theorem sum_inl (a : A) : ((sum e f).symm (.inl a)).val = (e.symm a).val := rfl

@[simp] theorem sum_inr (c : C) :
    ((sum e f).symm (.inr c)).val = Fintype.card A + (f.symm c).val := rfl

theorem sum_rank (u : A ⊕ C) :
    ((sum e f).symm u).val = Sum.elim (fun a => (e.symm a).val)
      (fun c => Fintype.card A + (f.symm c).val) u := by cases u <;> rfl

def prod : Enum (A × C) :=
  (finCongr (Fintype.card_prod A C)).trans (finProdFinEquiv.symm.trans (e.prodCongr f))

@[simp] theorem prod_pair (a : A) (c : C) :
    ((prod e f).symm (a,c)).val = (f.symm c).val + Fintype.card C * (e.symm a).val := rfl

theorem prod_fst (v : A × C) :
    ((prod e f).symm v).val / Fintype.card C = (e.symm v.1).val := by
  obtain ⟨a,c⟩ := v
  rw [prod_pair,Nat.add_mul_div_left _ _ (f.symm c).pos,Nat.div_eq_of_lt (f.symm c).isLt,
    Nat.zero_add]

theorem prod_snd (v : A × C) :
    ((prod e f).symm v).val % Fintype.card C = (f.symm v.2).val := by
  obtain ⟨a,c⟩ := v
  rw [prod_pair,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f.symm c).isLt]

noncomputable section
variable [DecidableEq A] (s : Finset A)

def selected (a : A) := decide (a ∈ s)

def subEquiv : SimplexBlockSplit.Fiber (selected s) true ≃ ↥s where
  toFun a := ⟨a.val,of_decide_eq_true a.property⟩
  invFun a := ⟨a.val,decide_eq_true a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sub : Enum ↥s :=
  (finCongr (Fintype.card_congr (subEquiv s)).symm).trans
    ((Border.fiber e (selected s) true).trans (subEquiv s))

theorem sub_rank (a : ↥s) : ((sub e s).symm a).val =
    Border.prior e (selected s) true (e.symm a.val).val := rfl

end
end Sudoku.Frontier.Offset.Rank
