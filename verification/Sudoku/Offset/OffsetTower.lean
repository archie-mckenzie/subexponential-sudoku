import Sudoku.Offset.OffsetTowerValues

/-! A single family of fixed programs for all stacks of Taylor rings.
The number of levels and the precision of every level are input data.
The representation remains the nested coefficient encoding at the
boundary, so a new outer level is compatible with a single jet operation. -/
namespace Sudoku.Frontier.Offset.Scalar
attribute [local instance] SimplexModArrays.Tower.ring
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  (r : Scalar B x K) (M : ∀ i, SimplexModArrays.Machine (K i))

private theorem towerArgs {hs : ι → List ℕ} (p : Tower.Plan B x hs) :
    Fast (fun j : Arguments (Tower.Elem M hs) => B j.1)
      (operands x (Tower.repr r M hs)) (operands x (Tower.repr r M hs)) := by
  let I := Arguments (Tower.Elem M hs)
  have a := (Tower.rep_size r M p).reindex fun j : I => ⟨j.1,j.2.1⟩
  have b := (Tower.rep_size r M p).reindex fun j : I => ⟨j.1,j.2.2⟩
  exact Fast.refl ((p.len.1.reindex (fun j : I => j.1)).pair (a.pair b))

def ofPlan {hs : ι → List ℕ} (p : Tower.Plan B x hs) :
    Scalar B x (fun i => (SimplexModArrays.tower (M i) (hs i)).scalar) where
  rep := Tower.repr r M hs
  size := Tower.rep_size r M p
  zero := Tower.zero r M p
  one := Tower.one r M p
  plus := by
    let I := Arguments (Tower.Elem M hs)
    let f : I → ι := Sigma.fst
    have u := r.towerArgs M p
    exact Tower.add (r.pull f u.fst) (fun j => M (f j)) (p.pull f u.fst)
      (z := fun j => j.2.1) (w := fun j => j.2.2) u.snd.fst u.snd.snd
  minus := by
    let I := Arguments (Tower.Elem M hs)
    let f : I → ι := Sigma.fst
    have u := r.towerArgs M p
    exact Tower.sub (r.pull f u.fst) (fun j => M (f j)) (p.pull f u.fst)
      (z := fun j => j.2.1) (w := fun j => j.2.2) u.snd.fst u.snd.snd
  times := by
    let I := Arguments (Tower.Elem M hs)
    let f : I → ι := Sigma.fst
    have u := r.towerArgs M p
    exact Tower.mul (r.pull f u.fst) (fun j => M (f j)) (p.pull f u.fst)
      (z := fun j => j.2.1) (w := fun j => j.2.2) u.snd.fst u.snd.snd

/-- The supplied base machine only selects the mathematical type of the
tower. All arithmetic instructions are obtained from the base scalar r. -/
def tower (hs : ι → List ℕ)
    (len : Fast B x (fun i => unary (hs i).length))
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (pos : ∀ i h, h ∈ hs i → 0 < h)
    (sz : Small B (fun i => ((hs i).map (fun h => 2*h+2)).prod)) :
    Scalar B x (fun i => (SimplexModArrays.tower (M i) (hs i)).scalar) :=
  r.ofPlan M ⟨len,tab,pos,sz⟩

end
end Sudoku.Frontier.Offset.Scalar
