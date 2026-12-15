import Sudoku.Offset.OffsetKernelFactor
import Sudoku.Offset.OffsetKernelInput

/-! A single factor of either product has an executable entry program
with a variable bit index and a variable input domain. -/
namespace Sudoku.Frontier.Offset.Kernel.Shape
open SimplexTaperPacket
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {r : Scalar B x K} {u h S J R : ι → ℕ}
  {t : ∀ i, K i} {j : ∀ i, Fin (u i)} {k : ∀ i, Fin (h i)}
  (s : Shape B x u h S J R)

theorem baseFactor (hj : Idx B x j) (ht : r.Has t) :
    Mat r s.dom (fun i => baseBit (h i) (S i) (J i) (j i) (t i)) := by
  let I := Arguments (Slots u h S J)
  let π : I → ι := Sigma.fst
  have c := s.dom.self.fst
  have ha : Fast (B ∘ π) (operands x s.dom.rep) (fun p => slot p.2.1) :=
    s.dom.self.snd.fst.congr fun p => congrFun (s.enc p.1) p.2.1
  have hb : Fast (B ∘ π) (operands x s.dom.rep) (fun p => slot p.2.2) :=
    s.dom.self.snd.snd.congr fun p => congrFun (s.enc p.1) p.2.2
  exact Factor.baseBit (r.pull π c) (i := fun p => j p.1) (t := fun p => t p.1)
    (c.trans (s.hu.reindex π)) ha hb (c.trans (hj.reindex π)) (c.trans (ht.reindex π))

theorem gaugeFactor (hj : Idx B x j) (hk : Idx B x k) (ht : r.Has t) :
    Mat r s.dom (fun i => gaugeBit (S i) (J i) (j i) (k i) (t i)) := by
  let I := Arguments (Slots u h S J)
  let π : I → ι := Sigma.fst
  have c := s.dom.self.fst
  have ha : Fast (B ∘ π) (operands x s.dom.rep) (fun p => slot p.2.1) :=
    s.dom.self.snd.fst.congr fun p => congrFun (s.enc p.1) p.2.1
  have hb : Fast (B ∘ π) (operands x s.dom.rep) (fun p => slot p.2.2) :=
    s.dom.self.snd.snd.congr fun p => congrFun (s.enc p.1) p.2.2
  exact Factor.gaugeBit (r.pull π c) (i := fun p => j p.1) (k := fun p => k p.1)
    (t := fun p => t p.1) (c.trans (s.hu.reindex π)) (c.trans (s.hh.reindex π))
    ha hb (c.trans (hj.reindex π)) (c.trans (hk.reindex π)) (c.trans (ht.reindex π))

theorem skip {n : ι → ℕ} {p : ∀ i, Fin (n i+1)} {z : ∀ i, Fin (n i)}
    (hp : Idx B x p) (hz : Idx B x z) :
    Idx B x (fun i => (p i).succAbove (z i)) := by
  apply ((hz.lt hp).cond hz (hz.add (Fast.const hp.1 (unary 1)))).congr
  intro i
  simp only [decide_eq_true_eq]
  by_cases e : (z i).val < (p i).val
  · simp only [Fin.succAbove_of_castSucc_lt _ _ e, ite_eq_left e, Fin.val_castSucc]
  · simp only [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_lt e), ite_eq_right e, Fin.val_succ]

end
end Sudoku.Frontier.Offset.Kernel.Shape
