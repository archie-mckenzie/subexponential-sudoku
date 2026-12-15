import Sudoku.Offset.SimplexCall
import Sudoku.Offset.SimplexBandCatalog
import Sudoku.Offset.SimplexOffsetDegrees

/-! Collecting row markers at sites and matching columns to their
receiving sites by a single permutation. -/

namespace Sudoku.Frontier.SimplexCallRoot
open Finset SimplexCall SimplexBandCatalog
open SimplexTaperPacket (Word)
open scoped Classical
noncomputable section

variable {I X Y K : Type} [Fintype I] [Fintype X] [Fintype Y]

/-- Relabel the columns without using any selected requests. -/
def match_columns [Nonempty X] [DecidableEq X]
    (e : I ≃ X × Y) (site : I → X) (n : ℕ)
    (h : ∀ x, (univ.filter fun i => site i = x).card = n) :
    {π : Equiv.Perm I // ∀ i, (e (π i)).1 = site i} := by
  have hc (x : X) : Fintype.card {i // site i = x} = n := by
    simpa only [Fintype.card_subtype] using h x
  have same : n = Fintype.card Y := by
    apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := X))
    calc
      _ = Fintype.card (Σ x, {i // site i = x}) := by simp [Fintype.card_sigma,hc]
      _ = Fintype.card I := Fintype.card_congr (Equiv.sigmaFiberEquiv site)
      _ = _ := (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  let pair := (Equiv.sigmaFiberEquiv site).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun x => Fintype.equivOfCardEq ((hc x).trans same)))
  refine ⟨pair.trans e.symm, fun i => ?_⟩
  change (e (e.symm (pair i))).1 = site i
  rw [e.apply_symm_apply]
  rfl

variable {W : Pool} [CommRing K]

/-- To evaluate a local weight, the other sites can use the base options. -/
def collect (site : I → W.X) (F : Pick W → I → K)
    (locality : ∀ a b : Pick W, ∀ i, a (site i) = b (site i) → F a i = F b i) :
    {t : ∀ x, W.OptionAt x → K // ∀ a : Pick W, weight univ t a = ∏ i, F a i} := by
  let t (x : W.X) (z : W.OptionAt x) :=
    ∏ i ∈ univ.filter (fun i => site i = x), F (Function.update W.base x z) i
  refine ⟨t, fun a => ?_⟩
  rw [← Finset.prod_fiberwise univ site (F a)]
  refine prod_congr rfl fun x _ => prod_congr rfl fun i hi => ?_
  apply locality
  rw [(mem_filter.mp hi).2, Function.update_self]

def extend (A : Matrix I I K) : Matrix (I ⊕ Empty) (I ⊕ Empty) K :=
  A.submatrix (Equiv.sumEmpty I Empty) (Equiv.sumEmpty I Empty)

theorem extend_det [DecidableEq I] (A : Matrix I I K) : (extend A).det = A.det :=
  Matrix.det_submatrix_equiv_self _ _

omit [Fintype I] in
/-- No inherited positions are present at the root. -/
theorem root_fit {P F : Type} {u h S J : ℕ} (r : Route W I P F u h S J)
    (d : Data K P F u h) (R : ℕ)
    (A : Pick W → Matrix I I K)
    (hA : ∀ a i j, A a i j = d.mat S J R (r.addr a i) (r.col j)) :
    Fits r d R (fun a => extend (A a)) where
  row := by
    intro a b i he
    funext j
    cases j with
    | inl j =>
      change A a i j = A b i j
      rw [hA, hA, r.read a b i he]
    | inr j => exact isEmptyElim j
  extra := by intro a b i; exact isEmptyElim i
  main := hA

theorem root_join [DecidableEq I] (f : Pick W → K) (A : Pick W → Matrix I I K)
    (t : ∀ x, W.OptionAt x → K)
    (hm : ∀ a : Pick W, f a = weight univ t a * (A a).det^2) :
    (∑ a, f a) =
      join (W := W) univ t (fun a => extend (A a)) (fun a => extend (A a)) := by
  have h : live W univ = univ := by simp [live]
  rw [join, h]
  apply sum_congr rfl
  intro a _
  rw [hm, extend_det, sq, mul_assoc]

variable {b u : ℕ} (board : Board b) (R U E M : Finset (Candidate b))

abbrev Catalog (u : ℕ) :=
  Picks board R U (E ∩ M) (SimplexOffsetDegrees.label (Word u))

variable {board R U E M}

def pool (a₀ : Catalog board R U E M u) : Pool where
  X := Word u
  OptionAt := Bundle board R U (E ∩ M) (SimplexOffsetDegrees.label (Word u))
  base := a₀

theorem empty {P : Type} [Fintype P] [DecidableEq P]
    (k : Cell b ⊕ P → ℕ) (A : Completion b → Matrix (Cell b ⊕ P) (Cell b ⊕ P) (Polynomial ℚ))
    (none : IsEmpty (Catalog board R U E M u)) :
    SimplexOffsetRecovery.total board R U E k A M = 0 := by
  rw [marked_sum board R U E (SimplexOffsetDegrees.label (Word u))]
  refine sum_eq_zero fun a _ => ?_
  exact (none.false a).elim

end
end Sudoku.Frontier.SimplexCallRoot
