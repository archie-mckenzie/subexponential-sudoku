import Sudoku.Offset.OffsetKernelProducts
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {u h S J R : ι → ℕ} {r : Scalar B x K}

theorem Shape.triple (s : Shape B x u h S J R)
    {a b : ∀ i, Slots u h S J i}
    (L M N : ∀ i, Matrix (Slots u h S J i) (Slots u h S J i) (K i))
    (hl : Mat r s.dom L) (hm : Mat r s.dom M) (hn : Mat r s.dom N)
    (ha : Fast B x (fun i => slot (a i)))
    (hb : Fast B x (fun i => slot (b i))) :
    r.Has (fun i => (L i * M i * N i) (a i) (b i)) :=
  s.eval (r := r) (z := a) (w := b)
    (M := fun i => L i * M i * N i) (Mat.mul (Mat.mul hl hm) hn) ha hb

end
end Sudoku.Frontier.Offset.Kernel
