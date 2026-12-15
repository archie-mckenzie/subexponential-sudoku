import Sudoku.Offset.OffsetJobStepChild
import Sudoku.Offset.OffsetViewEval
import Sudoku.Offset.OffsetJobSize

/-! A returned scalar is the jet at its parent. Read it using only the
unary address in the vector of returned values. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section
open scoped Classical

namespace Job
variable {s v : ℕ} (a : Job (s+1) (v+1))
abbrev returned (k : Fin (Fintype.card a.Id)) := (a.child (a.children k)).out
def answers := vec (Fintype.card a.Id) a.returned

end Job

variable {ι : Type} {s v : ι → ℕ} {a : Next s v} {x : ι → Bits}

theorem smallAnswers (a : Next s v) (hc : Small (fee a) (fun i => Fintype.card (a i).Id)) :
    Small (fee a) (fun i => (a i).answers.length) := by
  let J := Σ i, Fin (Fintype.card (a i).Id)
  let jobs : Jobs (fun j : J => s j.1) (fun j => v j.1) :=
    fun j => (a j.1).child ((a j.1).children j.2)
  exact Small.vec (fun i => (a i).returned) hc
    ((Job.sizes jobs).rep.reindex (fun j : J => ⟨j,(jobs j).value⟩))

theorem View.readAnswer (h : View a x) (hH : Fast (fee a) x (fun i => unary (a i).H))
    (hvec : Fast (fee a) x (fun i => (a i).answers)) (c : ∀ i, (a i).Id)
    (hc : Fast (fee a) x (fun i => pos (a i).children (c i))) :
    (h.ring.jet hH).Has (fun i => ((a i).child (c i)).value) := by
  have z := Fast.get (f := fun i => (a i).returned)
    (j := fun i => (a i).children.symm (c i)) hvec hc
  apply z.congr
  intro i
  rw [Job.returned,Equiv.apply_symm_apply]
  exact (h.rep_jet i ((a i).child (c i)).value).symm

end
end Sudoku.Frontier.Offset.Runner
