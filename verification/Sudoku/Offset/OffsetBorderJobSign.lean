import Sudoku.Offset.OffsetBorderJob
import Sudoku.Offset.OffsetBorderMatch
import Sudoku.Offset.OffsetJet
import Sudoku.Offset.OffsetJobStepEnum

/-! The monomial sign of each split uses only its auxiliary row and
column words. Evaluate it in the actual Taylor ring of the job. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexBlockSplit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type} {s v : ι → ℕ} {a : ∀ i, Job (s i + 1) (v i + 1)} {x : ι → Bits}
  (h : View a x) (hH : Fast (fee a) x (fun i => unary (a i).H))

theorem leftSign (l : ∀ i, (a i).leftTerm)
    (hl : Fast (fee a) x (fun i => pos (a i).leftOrder (l i))) (j : ∀ i, Fin (v i + 1)) :
    (h.ring.jet hH).Has (fun i => sign (a i).Jet ((a i).color (j i))
      (l i).2.1.1 (l i).2.1.2 ((a i).matchL (l i).1.val (l i).2)) := by
  obtain ⟨_,hr,hc⟩ := h.leftColors l hl
  exact Border.sign_scalar (A := fun i => (a i).A ⊕ ↥(l i).1.val) (I := fun i => (a i).I)
    (fun i => Border.aux (a i).ea (a i).dirs (l i).1.val)
    (fun i => (l i).2) hr hc (h.ring.jet hH) (fun i => (a i).color (j i))

theorem rightSign (q : ∀ i, (a i).rightTerm)
    (hq : Fast (fee a) x (fun i => pos (a i).rightOrder (q i))) (j : ∀ i, Fin (v i + 1)) :
    (h.ring.jet hH).Has (fun i => sign (a i).Jet ((a i).color (j i))
      (q i).2.1.1 (q i).2.1.2 ((a i).matchR (q i).1.val (q i).2)) := by
  obtain ⟨_,hr,hc⟩ := h.rightColors q hq
  exact Border.sign_scalar (A := fun i => (a i).D ⊕ ↥(q i).1.val) (I := fun i => (a i).I)
    (fun i => Border.aux (a i).ed (a i).dirs (q i).1.val)
    (fun i => (q i).2) hr hc (h.ring.jet hH) (fun i => (a i).color (j i))

end
end Sudoku.Frontier.Offset.Runner.View
