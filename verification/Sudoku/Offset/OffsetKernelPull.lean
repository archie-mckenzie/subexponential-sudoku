import Sudoku.Offset.OffsetKernelInput

/-! A node may be queried within a larger loop. Reuse the supplied data
by projecting the common context and passing the selected operand along. -/
namespace Sudoku.Frontier.Offset.Kernel
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F K : ι → Type} [∀ i, CommRing (K i)]
  {u h : ι → ℕ} {r : Scalar B x K} {p : Port P} {f : Port F} {d : Datum K P F u h}

private theorem replaceInput {I : ι → Type} {z w : ∀ i, I i → Bits} {y : ι → Bits}
    (a : Fast B y x)
    (m : Fast (fun j : Σ i, I i => B j.1)
      (fun j => pair (x j.1) (z j.1 j.2)) (fun j => w j.1 j.2)) :
    Fast (fun j : Σ i, I i => B j.1)
      (fun j => pair (y j.1) (z j.1 j.2)) (fun j => w j.1 j.2) := by
  let π := fun j : Σ i, I i => j.1
  have l : Small (B ∘ π) (fun j => (z j.1 j.2).length) := m.1.mono
    (fun j => by rw [pair_length]; exact Nat.le_add_left ..)
  have e := Fast.refl ((a.1.reindex π).pair l)
  exact ((e.fst.trans (a.reindex π)).pair e.snd).trans m

theorem Inputs.change (m : Inputs r p f d) {y : ι → Bits} (a : Fast B y x) :
    Inputs (r.change a) p f d where
  pinj := m.pinj
  finj := m.finj
  g := a.trans m.g
  a := a.trans m.a
  U := replaceInput (I := fun i => P i × F i) (z := fun i j => pair (p i j.1) (f i j.2))
    (w := fun i j => r.rep i ((d i).U j.1 j.2)) a m.U
  v := replaceInput (z := p) (w := fun i j => vec (u i) (fun l => r.rep i ((d i).v j l))) a m.v
  w := replaceInput (z := p) (w := fun i j => vec (h i) (fun l => r.rep i ((d i).w j l))) a m.w

theorem Inputs.pull (m : Inputs r p f d) (t : κ → ι) {y : κ → Bits}
    (a : Fast (B ∘ t) y (x ∘ t)) :
    Inputs (r.pull t a) (fun i => p (t i)) (fun i => f (t i)) (fun i => d (t i)) :=
  (m.reindex t).change a

end Sudoku.Frontier.Offset.Kernel
