import Sudoku.Offset.OffsetNatBits
import Sudoku.Offset.SyncWireIncidence

/-! Lift arithmetic incidence to the physical candidate and requirement
indices of the sparse search. -/
namespace Sudoku.Frontier.Offset.Fast
open InputIndices

variable {ι : Type} {B b : ι → ℕ} {x : ι → Bits}

theorem incidentNat {p u : ι → ℕ}
    (hb : Fast B x (fun i => unary (b i)))
    (hp : Fast B x (fun i => unary (p i)))
    (hu : Fast B x (fun i => unary (u i))) :
    Fast B x (fun i => [SyncWire.incident (b i) (u i) (p i)]) := by
  have q := hb.pow 2
  have n := hb.pow 4
  have c := hp.div q
  have s := hp.mod q
  have r := c.div q
  have t := c.mod q
  have h := (t.div hb).add (hb.mul (r.div hb))
  have two : Fast B x (fun _ => unary 2) := const hb.1 _
  have three : Fast B x (fun _ => unary 3) := const hb.1 _
  exact (hu.natEq c).boolOr ((hu.natEq (n.add (s.add (q.mul r)))).boolOr
    ((hu.natEq ((two.mul n).add (s.add (q.mul t)))).boolOr
      (hu.natEq ((three.mul n).add (s.add (q.mul h))))))

theorem incident {p : ∀ i, Candidate (b i)} {r : ∀ i, Requirement (b i)}
    (hb : Fast B x (fun i => unary (b i)))
    (hp : Fast B x (fun i => unary (candidateEquiv (b i) (p i)).val))
    (hr : Fast B x (fun i => unary (requirementEquiv (b i) (r i)).val)) :
    Fast B x (fun i => [decide (r i ∈ candidateEdge (p i))]) := by
  apply (hb.incidentNat hp hr).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [SyncWire.incident_iff, indexedEdge, Equiv.symm_apply_apply, List.mem_toFinset,
    mem_scope, decide_eq_true_eq]

end Sudoku.Frontier.Offset.Fast
