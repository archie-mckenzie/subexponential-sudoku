import Sudoku.Offset.OffsetKernelGaugeBits
import Sudoku.Offset.OffsetKernelMatrix

/-! Both ordered products in a packet and their versions omitting a
coordinate. Each selected bit is a concrete array lookup. -/
namespace Sudoku.Frontier.Offset.Kernel.Shape
open SimplexTaperPacket
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)] {r : Scalar B x K}
  {u h S J R n : ι → ℕ}

section Full
variable (s : Shape B x u h S J R)
  {a v p : ∀ i, Fin (u i) → K i} {g : ∀ i, Fin (u i) → Fin (h i)}

private theorem baseAlong (o : ∀ i, Fin (n i) → Fin (u i)) (hn : Num B x n)
    (ho : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => unary (o j.1 j.2).val))
    (ha : Values r a) (hv : Values r v) :
    Mat r s.dom (fun i => prodBits (fun j =>
      baseBit (h i) (S i) (J i) (o i j) (a i (o i j) * v i (o i j)))) := by
  let f := fun i (j : Fin (n i)) =>
    baseBit (h i) (S i) (J i) (o i j) (a i (o i j) * v i (o i j))
  apply Mat.prod (r := r) (d := s.dom) f hn
  let π : (Σ i, Fin (n i)) → ι := Sigma.fst
  let t := r.pull π (ctx hn)
  let z := fun j : Σ i, Fin (n i) => o j.1 j.2
  have af : t.Has (fun j => a j.1 (z j)) :=
    (Fast.trans (ctx hn) (ha.reindex π)).get (n := u ∘ π) (j := z) ho
  have vf : t.Has (fun j => v j.1 (z j)) :=
    (Fast.trans (ctx hn) (hv.reindex π)).get (n := u ∘ π) (j := z) ho
  exact (s.pull π (ctx hn)).baseFactor (j := z) (r := t) ho (t.mul af vf)

private theorem gaugeAlong (o : ∀ i, Fin (n i) → Fin (u i)) (hn : Num B x n)
    (ho : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => unary (o j.1 j.2).val))
    (hg : Groups B x g) (hp : Values r p) :
    Mat r s.dom (fun i => prodBits (fun j =>
      gaugeBit (S i) (J i) (o i j) (g i (o i j)) (p i (o i j)))) := by
  let f := fun i (j : Fin (n i)) =>
    gaugeBit (S i) (J i) (o i j) (g i (o i j)) (p i (o i j))
  apply Mat.prod (r := r) (d := s.dom) f hn
  let π : (Σ i, Fin (n i)) → ι := Sigma.fst
  let t := r.pull π (ctx hn)
  let z := fun j : Σ i, Fin (n i) => o j.1 j.2
  have gf := (Fast.trans (ctx hn) (hg.reindex π)).get (n := u ∘ π) (j := z) ho
  have pf : t.Has (fun j => p j.1 (z j)) :=
    (Fast.trans (ctx hn) (hp.reindex π)).get (n := u ∘ π) (j := z) ho
  exact (s.pull π (ctx hn)).gaugeFactor (j := z) (k := fun j => g j.1 (z j))
    (r := t) ho gf pf

theorem base (ha : Values r a) (hv : Values r v) :
    Mat r s.dom (fun i => SimplexTaperPacket.base (h i) (S i) (J i) (a i) (v i)) :=
  s.baseAlong (fun _ => id) s.hu (ctxIdx s.hu) ha hv

theorem gauge (hg : Groups B x g) (hp : Values r p) :
    Mat r s.dom (fun i => SimplexTaperPacket.gauge (S i) (J i) (g i) (p i)) :=
  s.gaugeAlong (fun _ => id) s.hu (ctxIdx s.hu) hg hp

end Full

section Drop
variable (s : Shape B x (fun i => n i + 1) h S J R)
  {a v p : ∀ i, Fin (n i + 1) → K i} {g : ∀ i, Fin (n i + 1) → Fin (h i)}
  {m : ∀ i, Fin (n i + 1)}

private theorem skipIndex (hn : Num B x n) (hm : Idx B x m) :
    Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => unary ((m j.1).succAbove j.2).val) := by
  let π : (Σ i, Fin (n i)) → ι := Sigma.fst
  exact skip (n := n ∘ π) (p := fun j => m j.1) (z := fun j => j.2)
    ((ctx hn).trans (hm.reindex π)) (ctxIdx hn)

theorem baseRest (hm : Idx B x m) (ha : Values r a) (hv : Values r v) :
    Mat r s.dom (fun i => SimplexTaperPacket.baseRest (h i) (S i) (J i)
      (m i) (a i) (v i)) := by
  have hn : Num B x n := s.hu.sub (Fast.const hm.1 (unary 1))
  exact s.baseAlong (fun i => (m i).succAbove) hn (skipIndex hn hm) ha hv

theorem gaugeRest (hm : Idx B x m) (hg : Groups B x g) (hp : Values r p) :
    Mat r s.dom (fun i => SimplexTaperPacket.gaugeRest (S i) (J i)
      (m i) (g i) (p i)) := by
  have hn : Num B x n := s.hu.sub (Fast.const hm.1 (unary 1))
  exact s.gaugeAlong (fun i => (m i).succAbove) hn (skipIndex hn hm) hg hp

end Drop
end
end Sudoku.Frontier.Offset.Kernel.Shape
