import Sudoku.Offset.OffsetScalar
import Sudoku.Offset.OffsetVec
namespace Sudoku.Frontier.Offset.Scalar
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K)

theorem context {y : ι → Bits} (h : Fast B y x) :
    Fast (fun j : Arguments K => B j.1) (operands y r.rep) (operands x r.rep) := by
  have a := r.size.reindex (fun j : Arguments K => (⟨j.1,j.2.1⟩ : Σ i, K i))
  have b := r.size.reindex (fun j : Arguments K => (⟨j.1,j.2.2⟩ : Σ i, K i))
  have t : Fast (fun j : Arguments K => B j.1) (operands y r.rep) (operands y r.rep) :=
    Fast.refl ((h.1.reindex (fun j : Arguments K => j.1)).pair (a.pair b))
  exact (t.fst.trans (h.reindex Sigma.fst)).pair t.snd

def change {y : ι → Bits} (h : Fast B y x) : Scalar B y K where
  rep := r.rep
  size := r.size
  zero := h.trans r.zero
  one := h.trans r.one
  plus := (r.context h).trans r.plus
  minus := (r.context h).trans r.minus
  times := (r.context h).trans r.times

def pull (f : κ → ι) {y : κ → Bits} (h : Fast (B ∘ f) y (x ∘ f)) :
    Scalar (B ∘ f) y (fun j => K (f j)) := (r.reindex f).change h
end Sudoku.Frontier.Offset.Scalar
