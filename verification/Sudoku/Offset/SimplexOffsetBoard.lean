import Sudoku.Offset.SimplexOffsetExtend
import Sudoku.Offset.SimplexOffsetDegrees
import Sudoku.Offset.SimplexOffsetDummy
import Sudoku.Offset.SimplexOffsetBits
import Sudoku.Offset.SimplexTaperRecovery

/-! A complete rectangular assignment of raw column-symbol targets with
exactly equal word quotas after padding. Dummies occupy all remaining slots. -/
namespace Sudoku.Frontier.SimplexOffsetBoard
open Finset SimplexOffsetExtend SimplexOffsetDegrees SimplexOffsetBits
open SimplexTaperRecovery (padded)
open scoped Classical

variable {b u K B d n : ℕ}

theorem real_room (hn : 0 < n) (room : 8*b^4 < K^2*B) :
    4*d*(2*b^4*d/n) ≤ K^2 * (d^2*(B/n+1)) := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ = 4*d*((2*b^4*d/n)*n) := by ring
    _ ≤ 4*d*(2*b^4*d) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = d^2*(8*b^4) := by ring
    _ ≤ d^2*(K^2*B) := Nat.mul_le_mul_left _ room.le
    _ ≤ d^2*(K^2*(n*(B/n+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ B hn).le)
    _ = _ := by ring

theorem reserve (hn : 0 < n) (fit : n * K^2 ≤ b) (room : 8*b^4 < K^2*B) :
    n ≤ b ∧ b^3 ≤ B/n ∧ (b/n+1)*b^3 ≤ K^2*B/n := by
  have hk : 0 < K^2 := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt room)
  have h : n ≤ b := (Nat.le_mul_of_pos_right _ hk).trans fit
  refine ⟨h,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hn).mpr
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = n*K^2*b^3 := by ring
      _ ≤ b*b^3 := Nat.mul_le_mul_right _ fit
      _ = b^4 := by ring
      _ ≤ _ := by omega
  · apply (Nat.le_div_iff_mul_le hn).mpr
    have h' : (b/n+1)*n ≤ 2*b := by
      rw [Nat.add_mul, one_mul]
      have := Nat.div_mul_le_self b n
      omega
    calc
      _ = (b/n+1)*n*b^3 := by ring
      _ ≤ 2*b*b^3 := Nat.mul_le_mul_right _ h'
      _ = 2*b^4 := by ring
      _ ≤ _ := by omega

theorem word_size (u : ℕ) : Fintype.card (Word u) = 2^u := by
  simp [Word]

theorem quotas (P : Type) [Fintype P] (X : Type) [Fintype X] [Nonempty X] [DecidableEq X]
    (total : Fintype.card X ∣ K^2*B)
    (enough : (b/Fintype.card X+1)*b^3 ≤ K^2*B/Fintype.card X)
    (size : b^4 + Fintype.card P = K^2 * B) :
    ∃ (m : ℕ) (q : X → ℕ), (∑ x, q x) = Fintype.card P ∧
      (∀ x, m ≤ q x ∧ q x ≤ m + b^3) ∧
      ∀ x, rowCount b x + q x = K^2*B/Fintype.card X := by
  let U := K^2*B/Fintype.card X
  let q := fun x : X => U - rowCount b x
  have eq (x : X) : rowCount b x + q x = U :=
    Nat.add_sub_of_le ((row_bounds b x).2.trans enough)
  refine ⟨U - (b/Fintype.card X+1)*b^3, q, ?_, ?_, eq⟩
  · have a := calc
      b^4 + ∑ x, q x = ∑ x : X, (rowCount b x + q x) := by
        rw [sum_add_distrib,row_sum]
      _ = Fintype.card X * U := by simp [eq]
      _ = K^2*B := Nat.mul_div_cancel' total
    exact Nat.add_left_cancel (a.trans size.symm)
  intro x
  obtain ⟨hl,hu⟩ := row_bounds b x
  rw [Nat.add_mul, one_mul] at hu ⊢
  unfold q
  omega

theorem board (P : Type) [Fintype P] (A : Type) [Fintype A] [DecidableEq A]
    (C : Finset (Candidate b))
    (deg : ∀ r : Requirement b, (C.filter fun a => r ∈ candidateEdge a).card ≤ d)
    (hd : 0 < d) (g : Fintype.card (Word u × A) = K)
    (fit : 2^u * K^2 ≤ b) (room : 8*b^4 < K^2*B)
    (size : b^4 + Fintype.card P = K^2 * B) :
    ∃ (O : Cell b ⊕ P → Finset (Word u)) (owner : Cell b ⊕ P → Word u)
      (f : Cell b ⊕ P ≃ ((Word u × A) × Fin K) × Fin B),
      (∀ x z, (univ.filter fun t => x ∈ O t ∧ (f t).1 = z).card ≤ (d^2+2)*(B/2^u+1)) ∧
      (∀ x, (univ.filter fun i => owner i = x).card = K^2*B/2^u) ∧
      (∀ v : Completion b, candidateSet v ⊆ C → ∀ i, owner i ∈ O (padded P v i)) ∧
      (∀ c : Cell b, owner (.inl c) = label (Word u) c.1.1) := by
  let Z := (Word u × A) × Fin K
  have hz : Fintype.card Z = K^2 := by
    rw [Fintype.card_prod,g,Fintype.card_fin, sq]
  have nw := word_size u
  have hfit : Fintype.card (Word u) * K^2 ≤ b := by rwa [nw]
  obtain ⟨small,space,enough⟩ := reserve Fintype.card_pos hfit room
  let H := d^2*(B/Fintype.card (Word u)+1)
  have space' : 2 * Fintype.card (Cell b) ≤ Fintype.card Z * B := by
    rw [card_cell,hz]
    omega
  have cap : 4*d*(2*b^4*d/Fintype.card (Word u)) ≤ Fintype.card Z * H := by
    rw [hz]
    exact real_room Fintype.card_pos room
  obtain ⟨f,hf⟩ := SimplexOffsetBalance.balance (owners C (Word u))
    (few C _ deg) (mass C deg small) space' cap (by unfold H; positivity)
  have total : Fintype.card (Word u) ∣ K^2*B := by
    have h : Fintype.card (Word u) ∣ K := by
      rw [Fintype.card_prod] at g
      exact ⟨_,g.symm⟩
    exact dvd_mul_of_dvd_left (dvd_pow h (by decide : 2 ≠ 0)) _
  obtain ⟨m,q,hq,hb,eq⟩ := quotas P (Word u) total enough size
  have hs : Fintype.card (Cell b) + Fintype.card P = Fintype.card Z * B := by
    rwa [card_cell,hz]
  obtain ⟨a,e,ha,he⟩ := SimplexOffsetExtend.padded (owners C (Word u)) f hs hf q
    (fun bin hc => SimplexOffsetDummy.assign bin q hc hq hb)
  let real := fun c : Cell b => label (Word u) c.1.1
  refine ⟨augment (owners C (Word u)) a, Sum.elim real a, e, ?_, ?_, ?_, fun _ => rfl⟩
  · intro x z
    apply (he x z).trans
    unfold H
    rw [← nw, Nat.add_mul]
    omega
  · intro x
    have l : (univ.filter fun i => Sum.elim real a i = x).card =
        rowCount b x + (univ.filter fun p => a p = x).card := by
      unfold rowCount
      rw [card_filter,Fintype.sum_sum_type,card_filter,card_filter]
      rfl
    rw [l,ha,eq,nw]
  · intro v hv i
    cases i with
    | inl c => exact hit C _ (c,v c) (hv (by simp))
    | inr p => exact mem_singleton_self _

end Sudoku.Frontier.SimplexOffsetBoard
