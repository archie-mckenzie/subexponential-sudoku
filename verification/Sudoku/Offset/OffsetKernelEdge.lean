import Sudoku.Offset.OffsetKernelFactor
import Sudoku.Offset.OffsetKernelInput
import Sudoku.Offset.OffsetKernelMatrixOps

/-! Matrix-level translations and corrections over the enumerable slot
domain. The defect is computed by a commutator and one multiplication.
The correction vanishes identically away from the two boundary layers. -/
namespace Sudoku.Frontier.Offset.Kernel.Shape
open SimplexTaperPacket SimplexTaperShellPoly
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {r : Scalar B x K} {u h S J R : ι → ℕ}
  {w : ∀ i, Fin (h i) → K i} {j : ∀ i, Fin (u i)} {g : ∀ i, Fin (h i)}
  (s : Shape B x u h S J R)

local notation "I" => Arguments (Slots u h S J)
local notation "π" => (fun p : I => Sigma.fst p)

private theorem first :
    Fast (B ∘ π) (operands x s.dom.rep) (fun p => slot p.2.1) :=
  s.dom.self.snd.fst.congr fun p => congrFun (s.enc p.1) p.2.1

private theorem second :
    Fast (B ∘ π) (operands x s.dom.rep) (fun p => slot p.2.2) :=
  s.dom.self.snd.snd.congr fun p => congrFun (s.enc p.1) p.2.2

private theorem bitMat (hj : Idx B x j) :
    Mat r s.dom (fun i => bitLift (K i) (h i) (S i) (J i) (j i)) := by
  have c := s.dom.self.fst
  exact Factor.bitLift (r.pull π c) (c.trans (s.hu.reindex π))
    s.first s.second (c.trans (hj.reindex π))

private theorem varMat (hg : Idx B x g) :
    Mat r s.dom (fun i => variableLift (K i) (u i) (S i) (J i) (g i)) := by
  have c := s.dom.self.fst
  exact Factor.variableLift (r.pull π c) (c.trans (s.hh.reindex π))
    s.first s.second (c.trans (hg.reindex π))

theorem shift (hw : Values r w) :
    Mat r s.dom (fun i => shiftBits (u i) (S i) (J i) (w i)) := by
  have c := s.dom.self.fst
  exact Factor.shiftBits (r.pull π c) (c.trans (s.hh.reindex π))
    (s.sm.reindex π) s.first s.second (c.trans (hw.reindex π))

theorem late (hw : Values r w) (hj : Idx B x j) :
    Mat r s.dom (fun i => lateCore (S i) (J i) (j i) (w i)) := by
  have c := s.dom.self.fst
  exact Factor.lateCore (r.pull π c) (c.trans (s.hu.reindex π)) (c.trans (s.hh.reindex π))
    (s.sm.reindex π) s.first s.second (c.trans (hj.reindex π)) (c.trans (hw.reindex π))

theorem edge (hw : Values r w) (hj : Idx B x j) (hg : Idx B x g) :
    Mat r s.dom (fun i => edgeDefect (S i) (J i) (j i) (g i) (w i)) := by
  have a := s.bitMat (r := r) hj
  have b := s.varMat (r := r) hg
  have t := s.shift hw
  have wg : r.Has (fun i => w i (g i)) := hw.get (j := g) hg
  have m := Mat.mul a (Mat.add (Mat.sub (Mat.mul b t) (Mat.mul t b)) (Mat.smul t wg))
  apply m.congr
  intro p
  have e := change_var (S p.1) (J p.1) (j p.1) (g p.1) (w p.1 (g p.1)) (w p.1)
  rw [sub_self, zero_smul, add_zero] at e
  exact congrArg (r.rep p.1) (congrFun (congrFun e p.2.1) p.2.2)

end
end Sudoku.Frontier.Offset.Kernel.Shape
