import Sudoku.Offset.OffsetSeedKernelData
import Sudoku.Offset.OffsetSeedKernelPorts

/-! Build the five inputs to a determinant call over an arbitrary
coefficient ring. A port number is expanded only at the point of use. -/
namespace Sudoku.Frontier.Offset.Seed
open SimplexOffset SimplexOffsetBits SimplexOffsetPacking Layout
open SimplexTaperShellPoly (Key)
open SimplexResidueRoot (dataZ Z)
noncomputable section
variable {ι : Type} {T b p u K D H h S J : ι → ℕ} {x : ι → Bits}
  {R : ι → Type} [∀ i, CommRing (R i)]
  {d : ∀ i, Routing (Rows (b i) (p i)) (Key (h i) (S i) (J i)) (u i) (K i) (D i) (H i)}

def packetPort (hu : Fast T x (fun i => unary (u i)))
    (hw : Fast T x (fun i => unary (2^u i)))
    (hK : Fast T x (fun i => unary (K i)))
    (hH : Fast T x (fun i => unary (H i))) :
    Kernel.Domain T x (fun i => Packet (Word (u i)) (K i) (H i)) :=
  (Kernel.words hu hw.small).product
    ((finPort ((Fast.const hu.1 (unary 2)).mul hK)).product (finPort hH))

def tagPort (hK : Fast T x (fun i => unary (K i))) (hD : Fast T x (fun i => unary (D i))) :
    Kernel.Domain T x (fun i => Fin (K i) × Fin (D i)) :=
  (finPort hK).product (finPort hD)

variable (tab : Tables T x d)
    (hK : Fast T x (fun i => unary (K i)))
    (hD : Fast T x (fun i => unary (D i)))
    (hH : Fast T x (fun i => unary (H i)))
    (hn : Fast T x (fun i => unary (b i^4+p i)))
    (hu : Fast T x (fun i => unary (u i)))
    (hw : Fast T x (fun i => unary (2^u i)))
    (hh : Fast T x (fun i => unary (h i)))
    (g : ∀ i, Fin (u i) → Fin (h i))
    (φ : ∀ i, Z →+* R i) (r : Scalar T x R)
    (hr : r.Has (fun i => φ i (Polynomial.C Polynomial.X)))

include tab hn hr in
private theorem readPayload :
    Fast (fun j : Σ i, Packet (Word (u i)) (K i) (H i) × (Fin (K i) × Fin (D i)) => T j.1)
      (fun j => pair (x j.1) (pair (Runner.pos ((packetPort hu hw hK hH).enum j.1) j.2.1)
        (Runner.pos ((tagPort hK hD).enum j.1) j.2.2)))
      (fun j => r.rep j.1 (((dataZ (d j.1) (g j.1)).change (φ j.1)).U j.2.1 j.2.2)) := by
  let I := Σ i, Packet (Word (u i)) (K i) (H i) × (Fin (K i) × Fin (D i))
  let π := fun j : I => j.1
  have e := jointRead (packetPort hu hw hK hH) (tagPort hK hD)
  have t := (Fast.refl e.1).fst
  exact fastPayload (P := fun j : I => j.2.1) (F := fun j : I => j.2.2)
    ((tab.reindex π).change t) (t.trans (hK.reindex π))
    (t.trans (hn.reindex π)) (t.trans (hu.reindex π))
    (t.trans (hw.reindex π)) e.fst e.snd
    (fun j => g j.1) (fun j => φ j.1) (r.pull π t) (t.trans (hr.reindex π))

include tab hn hh hr in
theorem inputsCore (hg : Kernel.Groups T x g) :
    Kernel.Inputs r (fun i => Runner.pos ((packetPort hu hw hK hH).enum i))
      (fun i => Runner.pos ((tagPort hK hD).enum i))
      (fun i => (dataZ (d i) (g i)).change (φ i)) := by
  let I := Σ i, Packet (Word (u i)) (K i) (H i)
  let π := fun j : I => j.1
  have e := portRead (packetPort hu hw hK hH)
  have t := (Fast.refl e.1).fst
  refine ⟨fun _ => portInjective _,fun _ => portInjective _,hg,?_,
    readPayload tab hK hD hH hn hu hw g φ r hr,?_,?_⟩
  · apply (scalarVec _ hu r (f := fun _ => 1) r.one).congr
    intro q
    simp only [dataZ,SimplexCall.Data.change,Function.comp_apply,Pi.one_apply,map_one]
  · exact fastMask (P := fun j : I => j.2) (t.trans (hu.reindex π)) e.fst
      (fun j => φ j.1) (r.pull π t)
  · let z := r.pull π t
    apply (scalarVec _ (t.trans (hh.reindex π)) z (f := fun _ => 0) z.zero).congr
    intro j
    simp only [dataZ,SimplexCall.Data.change,Function.comp_apply,Pi.zero_apply,map_zero]
    rfl

end
end Sudoku.Frontier.Offset.Seed
