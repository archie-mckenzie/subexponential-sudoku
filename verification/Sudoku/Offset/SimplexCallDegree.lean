import Sudoku.Offset.SimplexCallChange
import Sudoku.Offset.SimplexAuxDegree
import Sudoku.Offset.SimplexTaperPacketDegree

/-! The polynomial degree at a recursive call depends only on the active
rows. Rows and columns inherited from earlier cuts retain degree zero. -/
namespace Sudoku.Frontier.SimplexCall
open Matrix Polynomial Finset
open SimplexTaperPacketDegree (price)
noncomputable section

variable {W : Pool} {K I A B P F : Type} {u h S J H D R : ℕ}
    [CommRing K] [Fintype P]

theorem Data.lift_minor (d : Data K P F u h)
    (z : Fin u → K[X]) (w : P → Fin h → K[X])
    (hr : 1 ≤ R) (hrh : R ≤ H) (hz : ∀ i, (z i).natDegree ≤ 1)
    (hw : ∀ t j, (w t j).natDegree ≤ H)
    {L : Type} [Fintype L] [DecidableEq L]
    (p : L → P × SimplexTaperPacket.Slot u h S J)
    (q : L → F × SimplexTaperPacket.Slot u h S J) :
    (((d.lift z w).mat S J R).submatrix p q).det.natDegree ≤
      Fintype.card L * (H * (3*J)) + price P u h S J (Fintype.card L) := by
  refine SimplexTaperPacketDegree.minor d.g z (fun i => z i - z i ^ R)
    (fun t => C ∘ d.v t) w d.U (fun t i => (natDegree_mul_C_le _ _).trans (hz i)) ?_ hw p q
  intro i
  apply (natDegree_sub_le _ _).trans
  exact max_le ((hz i).trans (hr.trans hrh))
    (natDegree_pow_le.trans ((by simpa using Nat.mul_le_mul_left R (hz i) :
       R * (z i).natDegree ≤ R).trans hrh))

variable [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem det_degree (r : Route W I P F u h S J) (d : Data K P F u h)
    (R : ℕ) (z : Fin u → K[X]) (w : P → Fin h → K[X])
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (hr : 1 ≤ R) (hrh : R ≤ H) (hz : ∀ i, (z i).natDegree ≤ 1)
    (hw : ∀ t j, (w t j).natDegree ≤ H)
    (hd : ∀ n ≤ Fintype.card I, n * (H * (3*J)) + price P u h S J n ≤ D)
    (a : Pick W) :
    (deform r d R z w M a).det.natDegree ≤ D := by
  refine SimplexAuxDegree.full _ _ ?_ ?_ ?_
  · intro i j
    cases j <;> simp [deform,SimplexCall.update]
  · intro i j
    cases i <;> simp [deform,SimplexCall.update]
  · intro L _ _ p q hp _
    exact (d.lift_minor z w hr hrh hz hw (r.addr a ∘ p) (r.col ∘ q)).trans
      (hd _ (Fintype.card_le_of_injective p hp))

theorem join_degree [Fintype B] [DecidableEq B]
    (r : Route W I P F u h S J) (d : Data K P F u h)
    (R : ℕ) (z : Fin u → K[X]) (w : P → Fin h → K[X])
    (t : ∀ i, W.OptionAt i → K)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)
    (hr : 1 ≤ R) (hrh : R ≤ H) (hz : ∀ i, (z i).natDegree ≤ 1)
    (hw : ∀ t j, (w t j).natDegree ≤ H)
    (hd : ∀ n ≤ Fintype.card I, n * (H * (3*J)) + price P u h S J n ≤ D) :
    (join r.active (fun i x => C (t i x)) (deform r d R z w M) (deform r d R z w N)).natDegree ≤
      D + D := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  refine natDegree_mul_le_of_le ?_ (det_degree r d R z w N hr hrh hz hw hd a)
  unfold weight
  rw [← map_prod]
  exact (natDegree_C_mul_le _ _).trans (det_degree r d R z w M hr hrh hz hw hd a)

end
end Sudoku.Frontier.SimplexCall
