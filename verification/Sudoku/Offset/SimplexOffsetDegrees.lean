import Sudoku.Basic
import Sudoku.Offset.OffsetLayoutNumber

/-! Assign bands cyclically to words. Both a cell and a column-symbol
requirement have bounded degree after the sweep. The former bounds
the mass at a word, the latter the number of words at a target. -/

namespace Sudoku.Frontier.SimplexOffsetDegrees

open Finset
noncomputable section

variable {b d : ℕ}

def label (X : Type) [Fintype X] [Nonempty X] (i : Fin b) : X :=
  (Offset.Layout.numbering X).symm ⟨i.val % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩

def owners (C : Finset (Candidate b)) (X : Type) [Fintype X] [Nonempty X]
    [DecidableEq X] (t : Cell b) : Finset X :=
  (C.filter fun a => Requirement.colSymbol t.1 t.2 ∈ candidateEdge a).image
    (fun a => label X a.1.1.1)

theorem hit (C : Finset (Candidate b)) (X : Type) [Fintype X] [Nonempty X]
    [DecidableEq X] (a : Candidate b) (h : a ∈ C) :
    label X a.1.1.1 ∈ owners C X (a.1.2, a.2) := by
  exact mem_image.mpr ⟨a, mem_filter.mpr ⟨h, by simp⟩, rfl⟩

theorem few (C : Finset (Candidate b)) (X : Type) [Fintype X] [Nonempty X]
    [DecidableEq X] (deg : ∀ r : Requirement b, (C.filter fun a => r ∈ candidateEdge a).card ≤ d)
    (t : Cell b) : (owners C X t).card ≤ d :=
  card_image_le.trans (deg _)

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

def rowCount (b : ℕ) (x : X) : ℕ :=
  (univ.filter fun c : Cell b => label X c.1.1 = x).card

omit [DecidableEq X] in
theorem label_iff (x : X) (a : Fin b) :
    label X a = x ↔ a.val % Fintype.card X = (Offset.Layout.numbering X x).val := by
  rw [← (Offset.Layout.numbering X).injective.eq_iff]
  simp only [label, Equiv.apply_symm_apply, Fin.ext_iff]

theorem band_bounds (b : ℕ) (x : X) :
    b / Fintype.card X ≤ (univ.filter fun a : Fin b => label X a = x).card ∧
    (univ.filter fun a : Fin b => label X a = x).card ≤ b / Fintype.card X + 1 := by
  let n := Fintype.card X
  let r := (Offset.Layout.numbering X x).val
  have hr : r < n := (Offset.Layout.numbering X x).isLt
  constructor
  · let idx (j : Fin (b / n)) : Fin b :=
      ⟨r + n * j.val, calc
        _ < n + n * j.val := by omega
        _ = n * (j.val + 1) := by ring
        _ ≤ n * (b / n) := Nat.mul_le_mul_left n j.isLt
        _ ≤ b := Nat.mul_div_le b n⟩
    have sub : univ.image idx ⊆ univ.filter fun a : Fin b => label X a = x := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      refine mem_filter.mpr ⟨mem_univ _, (label_iff x _).mpr ?_⟩
      change (r + n * j.val) % n = r
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have inj : Function.Injective idx := by
      intro i j e
      have h : r + n * i.val = r + n * j.val := congrArg Fin.val e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (Nat.add_left_cancel h))
    simpa [card_image_of_injective _ inj, n] using card_le_card sub
  · rw [← card_range (b / Fintype.card X + 1)]
    apply card_le_card_of_injOn (fun a : Fin b => a.val / n)
    · intro a _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right a.isLt.le))
    · intro i hi j hj e
      have hi' := (label_iff x _).mp (mem_filter.mp hi).2
      have hj' := (label_iff x _).mp (mem_filter.mp hj).2
      apply Fin.ext
      change i.val / n = j.val / n at e
      have a : i.val % n = j.val % n := hi'.trans hj'.symm
      rw [← Nat.mod_add_div i.val n, ← Nat.mod_add_div j.val n, e, a]

theorem row_bounds (b : ℕ) (x : X) :
    b / Fintype.card X * b^3 ≤ rowCount b x ∧
    rowCount b x ≤ (b / Fintype.card X + 1) * b^3 := by
  let A := univ.filter fun a : Fin b => label X a = x
  have eq : rowCount b x = A.card * b^3 := by
    let rest : Finset (Fin b × Col b) := univ
    have r : rest.card = b^3 := by
      simp [rest, Col, Coord, Fintype.card_prod]
      ring
    rw [← r, ← card_product]
    unfold rowCount
    apply card_bij (fun c _ => (c.1.1, c.1.2, c.2))
    · intro c hc
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩, mem_univ _⟩
    · rintro ⟨⟨a,i⟩,c⟩ _ ⟨⟨a',i'⟩,c'⟩ _ h
      simpa [and_assoc] using h
    · rintro ⟨a,i,c⟩ h
      exact ⟨((a,i),c), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_product.mp h).1).2⟩, rfl⟩
  rw [eq]
  exact ⟨Nat.mul_le_mul_right _ (band_bounds b x).1, Nat.mul_le_mul_right _ (band_bounds b x).2⟩

theorem row_sum (b : ℕ) (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] :
    ∑ x : X, rowCount b x = b^4 := by
  unfold rowCount
  rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ, card_cell]

theorem mass (C : Finset (Candidate b))
    (deg : ∀ r : Requirement b, (C.filter fun a => r ∈ candidateEdge a).card ≤ d)
    (small : Fintype.card X ≤ b) (x : X) :
    (univ.filter fun t => x ∈ owners C X t).card ≤ 2 * b^4 * d / Fintype.card X := by
  let rows := univ.filter fun c : Cell b => label X c.1.1 = x
  let fromCell (c : Cell b) := (C.filter fun a => Requirement.cell c ∈ candidateEdge a).image
    (fun a => (a.1.2,a.2))
  have sub : (univ.filter fun t => x ∈ owners C X t) ⊆ rows.biUnion fromCell := by
    intro t ht
    obtain ⟨a,ha,hx⟩ := mem_image.mp (mem_filter.mp ht).2
    obtain ⟨hc,hr⟩ := mem_filter.mp ha
    obtain ⟨hcol,hs⟩ := (colSymbol_mem_candidateEdge ..).mp hr
    exact mem_biUnion.mpr ⟨a.1, mem_filter.mpr ⟨mem_univ _,hx⟩,
      mem_image.mpr ⟨a, mem_filter.mpr ⟨hc, by simp⟩, Prod.ext hcol.symm hs.symm⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ d
    (fun c _ => card_image_le.trans (deg _))).trans ?_)
  apply (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
  have h : (b / Fintype.card X + 1) * Fintype.card X ≤ 2 * b := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self b (Fintype.card X)
    omega
  calc
    _ ≤ (b / Fintype.card X + 1) * b^3 * d * Fintype.card X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (row_bounds b x).2)
    _ = (b / Fintype.card X + 1) * Fintype.card X * b^3 * d := by ring
    _ ≤ 2 * b * b^3 * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = _ := by ring

end
end Sudoku.Frontier.SimplexOffsetDegrees
