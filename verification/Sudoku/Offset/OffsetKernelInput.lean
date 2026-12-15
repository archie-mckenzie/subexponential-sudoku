import Sudoku.Offset.OffsetKernelBase
import Sudoku.Offset.OffsetKernelMatrixCtx

/-! Encoded inputs needed for the active entries of a determinant at one
node. Packet and tag encodings are abstract. A row of the data table is
read by giving its packet, independently of all other row selections. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexTaperShellPoly SimplexCall
noncomputable section
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F K : ι → Type} [∀ i, CommRing (K i)]
  {u h S J R : ι → ℕ}

abbrev Slots (u h S J : ι → ℕ) := fun i => Slot (u i) (h i) (S i) (J i)
abbrev Dir (P F : ι → Type) (u h S J : ι → ℕ) :=
  fun i => Directions (P i) (F i) (u i) (h i) (S i) (J i)
abbrev Datum (K P F : ι → Type) (u h : ι → ℕ) :=
  ∀ i, Data (K i) (P i) (F i) (u i) (h i)
abbrev Num (B : ι → ℕ) (x : ι → Bits) (a : ι → ℕ) :=
  Fast B x (fun i => unary (a i))
abbrev Idx (B : ι → ℕ) (x : ι → Bits) {n : ι → ℕ} (a : ∀ i, Fin (n i)) :=
  Num B x (fun i => (a i).val)

structure Shape (B : ι → ℕ) (x : ι → Bits) (u h S J R : ι → ℕ) where
  hu : Num B x u
  hh : Num B x h
  hS : Num B x S
  hJ : Num B x J
  hR : Num B x R
  sm : Small B (fun i => 2^(S i))
  dom : Domain B x (Slots u h S J)
  enc : ∀ i, dom.rep i = slot

abbrev Port (P : ι → Type) := ∀ i, P i → Bits
abbrev Values (r : Scalar B x K) {n : ι → ℕ} (a : ∀ i, Fin (n i) → K i) :=
  Fast B x (fun i => vec (n i) (fun j => r.rep i (a i j)))
abbrev Groups (B : ι → ℕ) (x : ι → Bits) {u h : ι → ℕ} (a : ∀ i, Fin (u i) → Fin (h i)) :=
  Fast B x (fun i => vec (u i) (fun j => unary (a i j).val))

structure Inputs (r : Scalar B x K) (p : Port P) (f : Port F)
    (d : Datum K P F u h) : Prop where
  pinj : ∀ i, Function.Injective (p i)
  finj : ∀ i, Function.Injective (f i)
  g : Groups B x (fun i => (d i).g)
  a : Values r (fun i => (d i).a)
  U : Fast (fun j : Σ i, P i × F i => B j.1)
    (fun j => pair (x j.1) (pair (p j.1 j.2.1) (f j.1 j.2.2)))
    (fun j => r.rep j.1 ((d j.1).U j.2.1 j.2.2))
  v : Fast (fun j : Σ i, P i => B j.1)
    (fun j => pair (x j.1) (p j.1 j.2))
    (fun j => vec (u j.1) (fun l => r.rep j.1 ((d j.1).v j.2 l)))
  w : Fast (fun j : Σ i, P i => B j.1)
    (fun j => pair (x j.1) (p j.1 j.2))
    (fun j => vec (h j.1) (fun l => r.rep j.1 ((d j.1).w j.2 l)))

def Shape.pull (s : Shape B x u h S J R) (t : κ → ι) {y : κ → Bits}
    (e : Fast (B ∘ t) y (x ∘ t)) :
    Shape (B ∘ t) y (u ∘ t) (h ∘ t) (S ∘ t) (J ∘ t) (R ∘ t) where
  hu := e.trans (s.hu.reindex t)
  hh := e.trans (s.hh.reindex t)
  hS := e.trans (s.hS.reindex t)
  hJ := e.trans (s.hJ.reindex t)
  hR := e.trans (s.hR.reindex t)
  sm := s.sm.reindex t
  dom := s.dom.pull t e
  enc i := s.enc (t i)

namespace Inputs
variable {r : Scalar B x K} {p : Port P} {f : Port F} {d : Datum K P F u h}
    (m : Inputs r p f d)
include m

theorem readU {z : ∀ i, P i} {q : ∀ i, F i}
    (hz : Fast B x (fun i => p i (z i))) (hq : Fast B x (fun i => f i (q i))) :
    r.Has (fun i => (d i).U (z i) (q i)) :=
  ((Fast.refl hz.1).pair (hz.pair hq)).trans (m.U.reindex fun i => ⟨i,z i,q i⟩)

theorem readV {z : ∀ i, P i} (hz : Fast B x (fun i => p i (z i))) :
    Values r (fun i => (d i).v (z i)) :=
  ((Fast.refl hz.1).pair hz).trans (m.v.reindex fun i => ⟨i,z i⟩)

theorem readW {z : ∀ i, P i} (hz : Fast B x (fun i => p i (z i))) :
    Values r (fun i => (d i).w (z i)) :=
  ((Fast.refl hz.1).pair hz).trans (m.w.reindex fun i => ⟨i,z i⟩)

theorem reindex (t : κ → ι) :
    Inputs (r.reindex t) (fun j => p (t j)) (fun j => f (t j)) (fun j => d (t j)) where
  pinj j := m.pinj (t j)
  finj j := m.finj (t j)
  g := m.g.reindex t
  a := m.a.reindex t
  U := m.U.reindex (fun j : Σ i, P (t i) × F (t i) => ⟨t j.1,j.2⟩)
  v := m.v.reindex (fun j : Σ i, P (t i) => ⟨t j.1,j.2⟩)
  w := m.w.reindex (fun j : Σ i, P (t i) => ⟨t j.1,j.2⟩)

end Inputs
end
end Sudoku.Frontier.Offset.Kernel
