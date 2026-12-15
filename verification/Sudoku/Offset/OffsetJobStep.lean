import Sudoku.Offset.OffsetJobStepChild
import Sudoku.Offset.OffsetJobStepTerms

/-! Each queried jet is the signed sum of products of two smaller job
values. This identity is over the same variable modulus, even when the
number of prior Taylor layers is nonzero. -/
namespace Sudoku.Frontier.Offset.Runner.Job
open SimplexCall SimplexRate SimplexSize SimplexBlockSplit
open scoped Classical
noncomputable section
variable {s v : ℕ} (a : Job (s+1) (v+1))

abbrev leftSign (i : Fin (v+1)) (l : a.leftTerm) :=
  sign a.Jet (a.color i) l.2.1.1 l.2.1.2 (a.matchL l.1.val l.2)

abbrev rightSign (i : Fin (v+1)) (q : a.rightTerm) :=
  sign a.Jet (a.color i) q.2.1.1 q.2.1.2 (a.matchR q.1.val q.2)

private theorem same_univ {X : Type} {p q : Fintype X} :
    @Finset.univ X p = @Finset.univ X q := by
  rw [Subsingleton.elim p q]

set_option maxHeartbeats 1400000 in
theorem point_eq (i : Fin (v+1)) :
    SimplexJets.jet a.H (Hermite.point a.K i) a.poly =
      ∑ l : a.leftTerm, ∑ q : a.rightTerm,
        a.leftSign i l * a.rightSign i q *
          (show a.Jet from (a.child (i,l,q,false)).value) *
          (show a.Jet from (a.child (i,l,q,true)).value) := by
  refine (a.point i).trans ((joined a.route (a.specialized i) a.lifted
    (a.leftAt i) (a.rightAt i) (a.fitL i) (a.fitR i)
    i (SimplexJets.eps a.K a.H) (SimplexJets.eps_pow a.K a.H)
    (a.factorsL i) (a.factorsR i) a.matchL a.matchR).trans ?_)
  refine Finset.sum_congr same_univ fun l _ => Finset.sum_congr same_univ fun q _ => ?_
  rfl

end
end Sudoku.Frontier.Offset.Runner.Job
