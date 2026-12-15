import Sudoku.Offset.SimplexJetDet

/-! Sequential evaluation of the division-free determinant recurrence.
After each pivot only the accumulated product and the remaining square
are retained. There is no recursion on earlier matrix entries. -/
namespace Sudoku.Frontier.Offset.Forward
open SimplexJetDet

variable {L : Type} [CommRing L] {N : ℕ}

abbrev State (L : Type) (n : ℕ) := L × Matrix (Fin n) (Fin n) L

private def advance (z : L) (H : ℕ) : (n : ℕ) → State L n → State L (n-1)
  | 0, s => s
  | _+1, (a,M) =>
    (a * (1+z*M 0 0), update z (geometric (z*M 0 0) H).1 M)

/-- A left-to-right scan of the pivots, starting with product one. -/
def states (z : L) (H : ℕ) (M : Matrix (Fin N) (Fin N) L) :
    (j : ℕ) → State L (N-j)
  | 0 => (1,M)
  | j+1 => cast (congrArg (State L) (Nat.sub_sub N j 1))
      (advance z H (N-j) (states z H M j))

theorem states_zero (z : L) (H : ℕ) (M : Matrix (Fin N) (Fin N) L) :
    states z H M 0 = (1,M) := by rw [states]

private theorem advance_spec (z : L) (H : ℕ) {n k : ℕ} (s : State L n)
    (e : n = k+1) (d : n-1 = k) :
    ∃ A : Matrix (Fin (k+1)) (Fin (k+1)) L,
      HEq s.2 A ∧ cast (congrArg (State L) d) (advance z H n s) =
        (s.1 * (1+z*A 0 0), update z (geometric (z*A 0 0) H).1 A) := by
  subst n
  obtain ⟨a,M⟩ := s
  exact ⟨M, HEq.rfl, rfl⟩

theorem states_step (z : L) (H : ℕ) (M : Matrix (Fin N) (Fin N) L) (j : Fin N) :
    ∃ A : Matrix (Fin (N-(j.val+1)+1)) (Fin (N-(j.val+1)+1)) L,
      HEq (states z H M j.val).2 A ∧ states z H M (j.val+1) =
        ((states z H M j.val).1 * (1+z*A 0 0),
          update z (geometric (z*A 0 0) H).1 A) := by
  rw [states]
  exact advance_spec z H (states z H M j.val) (by omega) (Nat.sub_sub N j.val 1)

private def finish (z : L) (H : ℕ) {n : ℕ} (s : State L n) :=
  s.1 * (eliminate z H n s.2).1

private theorem finish_cast (z : L) (H : ℕ) {n k : ℕ} (d : n = k) (s : State L n) :
    finish z H (cast (congrArg (State L) d) s) = finish z H s := by subst k; rfl

private theorem finish_advance (z : L) (H : ℕ) {n : ℕ} (s : State L n) :
    finish z H (advance z H n s) = finish z H s := by
  obtain ⟨a,M⟩ := s
  cases n with
  | zero => rfl
  | succ n =>
    simp only [finish, advance, eliminate, mul_assoc]
    rfl

private theorem finish_states (z : L) (H : ℕ) (M : Matrix (Fin N) (Fin N) L) (j : ℕ) :
    finish z H (states z H M j) = (eliminate z H N M).1 := by
  induction j with
  | zero => simp [states_zero, finish]
  | succ j ih => rw [states, finish_cast z H (Nat.sub_sub N j 1), finish_advance, ih]

private theorem finish_empty (z : L) (H : ℕ) {n : ℕ} (s : State L n) (h : n = 0) :
    finish z H s = s.1 := by subst n; simp [finish, eliminate]

theorem states_end (z : L) (H : ℕ) (M : Matrix (Fin N) (Fin N) L) :
    (states z H M N).1 = (eliminate z H N M).1 :=
  (finish_empty z H (states z H M N) (Nat.sub_self _)).symm.trans (finish_states z H M N)

end Sudoku.Frontier.Offset.Forward
