import Sudoku.Offset.OffsetSeedKernelHit
import Sudoku.Offset.OffsetKernelInput
import Sudoku.Offset.SimplexResidueRoot

/-! Uniform evaluation of the initial determinant data over any target
ring. The payload is a power of the inner marker on a successful hit.
The remaining entries are bit masks, group numbers, zeros and ones. -/
namespace Sudoku.Frontier.Offset.Seed
open SimplexOffset SimplexOffsetBits SimplexOffsetPacking Layout
open SimplexTaperShellPoly (Key)
open SimplexTaperPacketOrigin (mask)
open SimplexResidueRoot (dataZ Z)
open scoped Classical
noncomputable section

variable {ι : Type} {T b p u K D H h S J : ι → ℕ} {x : ι → Bits}
  {R : ι → Type} [∀ i, CommRing (R i)]
  {d : ∀ i, Routing (Rows (b i) (p i)) (Key (h i) (S i) (J i)) (u i) (K i) (D i) (H i)}
  {P : ∀ i, Packet (Word (u i)) (K i) (H i)}
  {F : ∀ i, Fin (K i) × Fin (D i)}

theorem fastPayload
    (tab : Tables T x d)
    (hK : Fast T x (fun i => unary (K i)))
    (hn : Fast T x (fun i => unary (b i^4+p i)))
    (hu : Fast T x (fun i => unary (u i)))
    (hw : Fast T x (fun i => unary (2^u i)))
    (hp : Fast T x (fun i => packetBits (P i)))
    (hf : Fast T x (fun i => tagBits (F i)))
    (g : ∀ i, Fin (u i) → Fin (h i))
    (φ : ∀ i, Z →+* R i) (r : Scalar T x R)
    (hr : r.Has (fun i => φ i (Polynomial.C Polynomial.X))) :
    r.Has (fun i => ((dataZ (d i) (g i)).change (φ i)).U (P i) (F i)) := by
  have hit := fastHit (P := P) (F := F) tab hK hn hu hw hp hf
  unfold packetBits at hp
  unfold tagBits at hf
  have j := hf.fst.add hK
  have o := hp.snd.fst
  have e : Fast T x (fun i => unary ((d i).layout.payloadDegree (P i) (F i))) :=
    ((j.sub o).pow 2).add ((o.sub j).pow 2)
  apply (hit.cond (r.pow hr e) r.zero).congr
  intro i
  by_cases yes : (d i).layout.hit (P i) (F i)
  · simp only [dataZ,SimplexCall.Data.change,Matrix.map_apply,Matrix.of_apply,
      decide_eq_true_eq,yes,ite_true,map_pow]
  · simp only [dataZ,SimplexCall.Data.change,Matrix.map_apply,Matrix.of_apply,
      decide_eq_true_eq,yes,ite_false,map_zero]

theorem fastMask
    (hu : Fast T x (fun i => unary (u i)))
    (hp : Fast T x (fun i => Kernel.word (P i).1))
    (φ : ∀ i, Z →+* R i) (r : Scalar T x R) :
    Fast T x (fun i => vec (u i) (fun l => r.rep i (φ i (mask Z (P i).1 l)))) := by
  let π := fun j : Σ i, Fin (u i) => j.1
  have t := Kernel.arg hu
  unfold Kernel.word at hp
  have bit := (t.fst.trans (hp.reindex π)).get (j := fun j => j.2) t.snd
  apply Fast.vec _ hu
  apply (bit.cond (t.fst.trans (r.one.reindex π)) (t.fst.trans (r.zero.reindex π))).congr
  intro j
  simp only [mask,Function.comp_apply,π]
  split <;> simp

theorem scalarVec (n : ι → ℕ)
    (hn : Fast T x (fun i => unary (n i)))
    (r : Scalar T x R) {f : ∀ i, R i} (hf : r.Has f) :
    Fast T x (fun i => vec (n i) (fun _ => r.rep i (f i))) := by
  apply Fast.vec _ hn
  exact (Kernel.arg hn).fst.trans (hf.reindex Sigma.fst)

end
end Sudoku.Frontier.Offset.Seed
