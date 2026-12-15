import Sudoku.Offset.SimplexModArrays

/-! A single natural number addresses a coefficient of the whole tower.
The low-order digit selects the outermost jet. The existence of an index
ensures that each radix in its address is positive. -/

namespace Sudoku.Frontier.Offset.Tower
open SimplexModArrays
attribute [local instance] SimplexModArrays.Tower.ring
noncomputable section

variable {K : Type} [CommRing K] (M : Machine K)

theorem head_pos {h : ℕ} {hs : List ℕ} (j : Fin (h::hs).prod) : 0 < h := by
  have hj : 0 < (h::hs).prod := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [List.prod_cons] at hj
  exact Nat.pos_of_mul_pos_right hj

def lo {h : ℕ} {hs : List ℕ} (j : Fin (h::hs).prod) : Fin h :=
  ⟨j.val % h, Nat.mod_lt _ (head_pos j)⟩

def hi {h : ℕ} {hs : List ℕ} (j : Fin (h::hs).prod) : Fin hs.prod :=
  ⟨j.val / h, (Nat.div_lt_iff_lt_mul (head_pos j)).mpr
    (by simpa only [List.prod_cons, Nat.mul_comm hs.prod h] using j.isLt)⟩

def pack : (hs : List ℕ) → (tower M hs).scalar → Fin hs.prod → K
  | [], x, _ => x
  | h::hs, x, j => pack hs (SimplexJetArrays.pack (H:=h) (K:=(tower M hs).scalar) x
      (lo j)) (hi j)

theorem pack_nil (x : K) (j : Fin ([] : List ℕ).prod) : pack M [] x j = x := rfl

theorem pack_cons (h : ℕ) (hs : List ℕ) (x : (tower M (h::hs)).scalar)
    (j : Fin (h::hs).prod) :
    pack M (h::hs) x j = pack M hs (SimplexJetArrays.pack
      (K:=(tower M hs).scalar) (H:=h) x (lo j)) (hi j) := rfl

theorem pack_add (hs : List ℕ) (x y : (tower M hs).scalar) (j : Fin hs.prod) :
    pack M hs (x+y) j = pack M hs x j + pack M hs y j := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [pack_cons, pack_cons, pack_cons]
    rw [← ih]
    exact congrArg (fun z => pack M hs z (hi j)) (congrFun
      (SimplexJetArrays.pack_add (K:=(tower M hs).scalar) (H:=h) x y) (lo j))

theorem pack_zero (hs : List ℕ) (j : Fin hs.prod) :
    pack M hs 0 j = 0 := by
  simpa using pack_add M hs 0 0 j

theorem pack_sub (hs : List ℕ) (x y : (tower M hs).scalar) (j : Fin hs.prod) :
    pack M hs (x-y) j = pack M hs x j - pack M hs y j := by
  rw [eq_sub_iff_add_eq, ← pack_add, sub_add_cancel]

theorem pack_sum {I : Type} [Fintype I] (hs : List ℕ)
    (f : I → (tower M hs).scalar) (j : Fin hs.prod) :
    pack M hs (∑ i, f i) j = ∑ i, pack M hs (f i) j := by
  let a : (tower M hs).scalar →+ K := {
    toFun := fun z => pack M hs z j
    map_zero' := pack_zero M hs j
    map_add' := fun x y => pack_add M hs x y j }
  exact map_sum a f Finset.univ

theorem pack_one (hs : List ℕ) (j : Fin hs.prod) :
    pack M hs 1 j = if j.val = 0 then 1 else 0 := by
  induction hs with
  | nil =>
    have h : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    rw [ite_eq_left h]
    rfl
  | cons h hs ih =>
    rw [pack_cons]
    have e : SimplexJetArrays.pack (K:=(tower M hs).scalar) (H:=h) 1 =
        SimplexJetArrays.uniform 1 := by
      simpa using SimplexJetArrays.pack_const (H:=h) (1 : (tower M hs).scalar)
    change pack M hs (SimplexJetArrays.pack (K:=(tower M hs).scalar) (H:=h) 1 (lo j))
      (hi j) = _
    rw [e, SimplexJetArrays.uniform]
    by_cases hj : j.val = 0
    · simp [lo, hi, hj, ih]
    split
    next hx =>
      have hz : (hi j).val ≠ 0 := by
        intro hy
        have hh := Nat.mod_add_div j.val h
        rw [show j.val % h = 0 from hx, show j.val / h = 0 from hy] at hh
        omega
      rw [ih,ite_eq_right hz]
    next => rw [pack_zero]

end
end Sudoku.Frontier.Offset.Tower
