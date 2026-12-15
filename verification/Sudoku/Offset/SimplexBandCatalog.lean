import Sudoku.Offset.SimplexOffsetRecovery
import Sudoku.Offset.SimplexTaperPacketBit

/-! A Cartesian catalogue for the two-marker sum. An owner word controls
all the bands assigned to it. Column uniqueness is checked later by the
determinant, so the catalogue is a product even when the pins overlap. -/

namespace Sudoku.Frontier.SimplexBandCatalog

open Finset CauchyJoin ThirdDigitJoin
open SimplexTaperPacket (Word)
noncomputable section
open scoped Classical

variable {b u : ℕ}

abbrev Band (b : ℕ) := Fin b × Col b → Symbol b

def rowCell (i : Fin b) (z : Fin b × Col b) : Cell b := ((i,z.1),z.2)

def part (f : Completion b) (i : Fin b) : Band b := fun z => f (rowCell i z)

variable (B : Board b) (R U E : Finset (Candidate b)) (label : Fin b → Word u)

def valid (i : Fin b) (p : Band b) : Prop :=
  (∀ z s, B (rowCell i z) = some s → p z = s) ∧
  (∀ z s, (rowCell i z, s) ∈ R ∪ U → p z = s) ∧
  (∀ z, (rowCell i z, p z) ∈ E) ∧
  (∀ r s, ∃! c, p (r,c) = s) ∧
  (∀ j s, ∃! o : Coord b, p (o.1,(j,o.2)) = s)

theorem factor (f : Completion b) :
    LeftOK B R U E f ↔ ∀ i, valid B R U E i (part f i) := by
  constructor
  · rintro ⟨given, pins, mask, rows, boxes⟩ i
    refine ⟨fun z => given (rowCell i z), fun z s h => pins (rowCell i z,s) h,
      fun z => mask ?_, fun r => rows (i,r), fun j => boxes (i,j)⟩
    exact (mem_candidateSet _ _).mpr rfl
  · intro h
    refine ⟨fun c => (h c.1.1).1 (c.1.2,c.2), ?_, ?_,
      fun r => (h r.1).2.2.2.1 r.2, fun z => (h z.1).2.2.2.2 z.2⟩
    · exact fun a ha => (h a.1.1.1).2.1 (a.1.1.2,a.1.2) a.2 ha
    intro a ha
    have he := (mem_candidateSet _ _).mp ha
    rcases a with ⟨⟨⟨i,r⟩,c⟩,s⟩
    change f ((i,r),c) = s at he
    subst s
    exact (h i).2.2.1 (r,c)

abbrev Choice (i : Fin b) := {p : Band b // valid B R U E i p}

abbrev Bundle (x : Word u) :=
  (i : {i // label i = x}) → Choice B R U E i.val

abbrev Picks := (x : Word u) → Bundle B R U E label x

section
variable {B R U E label}

def value (x : Word u) (a : Bundle B R U E label x) (c : Cell b)
    (hc : label c.1.1 = x) : Symbol b :=
  (a ⟨c.1.1,hc⟩).val (c.1.2,c.2)

def grid (a : Picks B R U E label) : Completion b :=
  fun c => value (label c.1.1) (a (label c.1.1)) c rfl

theorem legal (a : Picks B R U E label) : LeftOK B R U E (grid a) :=
  (factor _ _ _ _ _).mpr fun i => (a (label i) ⟨i,rfl⟩).property

theorem local_value (a a' : Picks B R U E label) (c : Cell b)
    (h : a (label c.1.1) = a' (label c.1.1)) : grid a c = grid a' c := by
  unfold grid
  rw [h]

def choose (f : Completion b) (h : LeftOK B R U E f) : Picks B R U E label :=
  fun _ i => ⟨part f i.val, (factor _ _ _ _ _).mp h i.val⟩

theorem grid_choose (f : Completion b) (h : LeftOK B R U E f) :
    grid (choose (label := label) f h) = f := rfl

theorem choose_grid (a : Picks B R U E label) :
    choose (label := label) (grid a) (legal a) = a := by
  funext x i
  obtain ⟨i,hi⟩ := i
  subst x
  rfl

theorem grid_injective :
    Function.Injective (grid (B := B) (R := R) (U := U) (E := E) (label := label)) := by
  intro a a' he
  rw [← choose_grid a, ← choose_grid a']
  exact congrArg (fun z : {f // LeftOK B R U E f} => choose (label := label) z.val z.property)
    (Subtype.ext he : (⟨grid a,legal a⟩ : {f // LeftOK B R U E f}) = ⟨grid a',legal a'⟩)

end

theorem sum_grid {A : Type*} [AddCommMonoid A] (F : Completion b → A) :
    (∑ f ∈ univ.filter (LeftOK B R U E), F f) =
      ∑ a : Picks B R U E label, F (grid a) := by
  symm
  refine sum_bij (fun a _ => grid a) (fun a _ => mem_filter.mpr ⟨mem_univ _,legal a⟩)
    (fun _ _ _ _ h => grid_injective h) ?_ (fun _ _ => rfl)
  intro f hf
  exact ⟨choose f (mem_filter.mp hf).2, mem_univ _, rfl⟩

theorem choice_size (i : Fin b) : Fintype.card (Choice B R U E i) ≤ (b^2)^(b^3) := by
  refine (Fintype.card_le_of_injective (Subtype.val : Choice B R U E i → Band b)
    Subtype.val_injective).trans_eq ?_
  simp only [Band, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Symbol, Col, Coord]
  rw [sq, show b^3 = b * (b*b) by ring]

theorem bundle_size (x : Word u) :
    Fintype.card (Bundle B R U E label x) ≤
      (b^2)^(Fintype.card {i // label i = x} * b^3) := by
  unfold Bundle
  rw [Fintype.card_pi]
  refine (prod_le_prod (s := univ) (fun i _ => choice_size B R U E i.val)).trans_eq ?_
  rw [prod_const, card_univ, ← pow_mul, Nat.mul_comm (b^3)]

theorem bundle_size_cap (n : ℕ) (x : Word u) (cap : Fintype.card {i // label i = x} ≤ n) :
    Fintype.card (Bundle B R U E label x) ≤ (b^2)^(n * b^3) := by
  refine (bundle_size B R U E label x).trans ?_
  by_cases hb : b = 0
  · subst b
    simp
  exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _ cap)

/-- Only the words remaining at a leaf contribute choices there. -/
theorem leaf_size (n : ℕ) (cap : ∀ x, Fintype.card {i // label i = x} ≤ n)
    (W : Finset (Word u)) :
    Fintype.card ((x : ↥W) → Bundle B R U E label x.val) ≤
      (b^2)^(W.card * (n * b^3)) := by
  rw [Fintype.card_pi]
  refine (prod_le_prod (s := univ)
    (fun x _ => bundle_size_cap B R U E label n x.val (cap _))).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul, Nat.mul_comm (n*b^3)]

open SimplexOffsetRecovery
open SimplexTaperRecovery (padded)
open Polynomial

section
variable {B R U E label} {P : Type}

/-- The word of a padded row may be prescribed independently. -/
def owner (label : Fin b → Word u) (pad : P → Word u) : Cell b ⊕ P → Word u :=
  Sum.elim (fun c => label c.1.1) pad

theorem target_local (pad : P → Word u) (a a' : Picks B R U E label)
    (i : Cell b ⊕ P) (h : a (owner label pad i) = a' (owner label pad i)) :
    padded P (grid a) i = padded P (grid a') i := by
  cases i with
  | inl c =>
    exact congrArg Sum.inl (Prod.ext rfl (local_value a a' c h))
  | inr _ => rfl

theorem target_allowed (a : Picks B R U E label) (c : Cell b) :
    (c,grid a c) ∈ E :=
  (legal a).2.2.1 ((mem_candidateSet _ _).mpr rfl)

end

theorem marked_sum {P : Type} [Fintype P] [DecidableEq P]
    (k : Cell b ⊕ P → ℕ) (A : Completion b → Matrix (Cell b ⊕ P) (Cell b ⊕ P) ℚ[X])
    (M : Finset (Candidate b)) :
    total B R U E k A M =
      ∑ a : Picks B R U (E ∩ M) label, marked k (padded P (grid a)) (A (grid a)) :=
  sum_grid B R U (E ∩ M) label (fun f => marked k (padded P f) (A f))

end
end Sudoku.Frontier.SimplexBandCatalog
