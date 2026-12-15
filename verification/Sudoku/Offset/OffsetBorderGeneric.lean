import Sudoku.Offset.OffsetBorderDefs
import Sudoku.Offset.SimplexCallPay

/-! The recursion has one child for each interpolation node, pair of
balanced terms and branch colour. The sums here count the actual typed
child keys, including both independently chosen sets of directions. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexColorPair SimplexBlockSplit SimplexCall SimplexSize SimplexRate Finset
open scoped Classical
noncomputable section

variable (A B : Type) [Fintype A] [Fintype B] {D : Type}

abbrev Child (d : D → ℕ) (H v : ℕ) :=
  Fin (v+1) × Term A d H × Term B d H × Bool

variable [Fintype D] [DecidableEq D] [DecidableEq A] [DecidableEq B]

theorem sum_term {G : Type*} [AddCommMonoid G] (d : D → ℕ) (H : ℕ)
    (z : ∀ l : Finset D, Pair (A ⊕ ↥l) → G) :
    (∑ t : Term A d H, z t.1.val t.2) =
      ∑ l ∈ univ.filter (fun l : Finset D => (∑ j ∈ l, d j) < H),
        ∑ p : Pair (A ⊕ ↥l), z l p := by
  rw [Fintype.sum_sigma]
  exact (sum_subtype _ (fun _ => by simp) (fun l => ∑ p, z l p)).symm

theorem term_pos (d : D → ℕ) {H : ℕ} (h : 0 < H) :
    0 < Fintype.card (Term A d H) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨⟨∅, by simp [h]⟩,⟨(fun _ => false,fun _ => false),fun _ => rfl⟩⟩⟩

variable {C k N s v : ℕ} (b₀ : ℕ)

private theorem sum_children (d : D → ℕ) (C k N s v : ℕ) :
    (∑ j : Child A B d (order C k N s) v,
      charge C k N b₀ s (Fiber j.2.1.2.1.1 j.2.2.2) (Fiber j.2.2.1.2.1.1 j.2.2.2)) ≤
      (v+1) * SimplexBorderRun.work A B C k N b₀ (early C k N) (late k N) s d := by
  let w {X Y : Type} [Fintype X] [Fintype Y] (p : Pair X) (q : Pair Y) (b : Bool) :=
    SimplexBorderRun.child C k N b₀ (early C k N) (late k N) s p q b
  rw [Fintype.sum_prod_type]
  change (∑ _i : Fin (v+1), ∑ j : Term A d (order C k N s) × Term B d (order C k N s) × Bool,
    w j.1.2 j.2.1.2 j.2.2) ≤ _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  apply Nat.mul_le_mul_left
  rw [Fintype.sum_prod_type]
  change (∑ p : Term A d (order C k N s),
    ∑ j : Term B d (order C k N s) × Bool, w p.2 j.1.2 j.2) ≤ _
  rw [sum_term A d (order C k N s)
    (fun _ p => ∑ j : Term B d (order C k N s) × Bool, w p j.1.2 j.2)]
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro p _
  rw [Fintype.sum_prod_type]
  change (∑ q : Term B d (order C k N s), ∑ b : Bool, w p q.2 b) ≤ _
  rw [sum_term B d (order C k N s)
    (fun _ q => ∑ b : Bool, w p q b)]
  apply sum_le_sum
  intro m _
  apply sum_le_sum
  intro q _
  rw [Fintype.sum_bool]
  change w p q true + w p q false ≤ 2^b₀ + w p q false + w p q true
  exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_right (Nat.le_add_left ..) _)

theorem generic_charge (d : D → ℕ) (hk : 0 < k) (hp : ∀ j, 0 < d j)
    (he : (univ.filter fun j => d j < k).card ≤ early C k N s)
    (hl : (univ.filter fun j => k ≤ d j).card ≤ late k N s)
    (hv : v+1 ≤ 2^(2*k)) :
    1 + (∑ j : Child A B d (order C k N s) v,
      charge C k N b₀ s (Fiber j.2.1.2.1.1 j.2.2.2) (Fiber j.2.2.1.2.1.1 j.2.2.2)) ≤
      charge C k N b₀ (s+1) A B := by
  refine le_trans ?_ (SimplexBorderRun.budget A B C k N b₀ (early C k N) (late k N) s
    d hk hp he hl (v+1) hv)
  exact Nat.add_le_add (Nat.one_le_pow b₀ 2 (by decide))
    ((sum_children A B b₀ d C k N s v).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

theorem generic_card (d : D → ℕ) (C k N s v : ℕ) :
    Fintype.card (Child A B d (order C k N s) v) ≤
    1 + (∑ j : Child A B d (order C k N s) v,
      charge C k N b₀ s (Fiber j.2.1.2.1.1 j.2.2.2) (Fiber j.2.2.1.2.1.1 j.2.2.2)) := by
  have ones : Fintype.card (Child A B d (order C k N s) v) =
      ∑ _j : Child A B d (order C k N s) v, (1:ℕ) := by rw [sum_const,card_univ,smul_eq_mul,mul_one]
  rw [ones]
  refine le_trans ?_ (Nat.le_add_left ..)
  apply sum_le_sum
  exact fun _ _ => le_trans (Nat.one_le_pow b₀ 2 (by decide)) (SimplexBorderRun.base_le ..)

theorem generic_terms (d : D → ℕ) (H v u : ℕ) (hp : 0 < H)
    (hw : Fintype.card (Child A B d H v) ≤ u) :
    Fintype.card (Term A d H) ≤ u ∧ Fintype.card (Term B d H) ≤ u := by
  have a := term_pos A d hp
  have b := term_pos B d hp
  simp only [Child,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hw
  have h' := (Nat.le_mul_of_pos_left _ (Nat.succ_pos v)).trans hw
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.mul_pos b (by decide : 0 < 2))).trans h',
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left _ a)).trans h'⟩

end
end Sudoku.Frontier.Offset.Border
