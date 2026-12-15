import Sudoku.Offset.OffsetIter

/-! A family of explicitly encoded rings with uniform executable operations.
The arguments to those operations are supplied together with the input.
Every binary operation must work on every element of each ring. -/
namespace Sudoku.Frontier.Offset

variable {ι : Type}
abbrev Arguments (K : ι → Type) := Σ i, K i × K i
def operands {K : ι → Type} (x : ι → Bits) (rep : ∀ i, K i → Bits)
    (j : Arguments K) : Bits :=
  pair (x j.1) (pair (rep j.1 j.2.1) (rep j.1 j.2.2))

structure Scalar (B : ι → ℕ) (x : ι → Bits) (K : ι → Type) [∀ i, CommRing (K i)] where
  rep : ∀ i, K i → Bits
  size : Small (fun j : Σ i, K i => B j.1) (fun j => (rep j.1 j.2).length)
  zero : Fast B x (fun i => rep i 0)
  one : Fast B x (fun i => rep i 1)
  plus : Fast (fun j : Arguments K => B j.1) (operands x rep)
    (fun j => rep j.1 (j.2.1+j.2.2))
  minus : Fast (fun j : Arguments K => B j.1) (operands x rep)
    (fun j => rep j.1 (j.2.1-j.2.2))
  times : Fast (fun j : Arguments K => B j.1) (operands x rep)
    (fun j => rep j.1 (j.2.1*j.2.2))

namespace Scalar
variable {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K)
abbrev Has (a : ∀ i, K i) := Fast B x (fun i => r.rep i (a i))
variable {a b : ∀ i, K i}

theorem add (ha : r.Has a) (hb : r.Has b) : r.Has (fun i => a i+b i) :=
  ((Fast.refl ha.1).pair (ha.pair hb)).trans
    (r.plus.reindex (fun i => ⟨i,a i,b i⟩))

theorem sub (ha : r.Has a) (hb : r.Has b) : r.Has (fun i => a i-b i) :=
  ((Fast.refl ha.1).pair (ha.pair hb)).trans
    (r.minus.reindex (fun i => ⟨i,a i,b i⟩))

theorem mul (ha : r.Has a) (hb : r.Has b) : r.Has (fun i => a i*b i) :=
  ((Fast.refl ha.1).pair (ha.pair hb)).trans
    (r.times.reindex (fun i => ⟨i,a i,b i⟩))

def reindex {κ : Type} (f : κ → ι) :
    Scalar (B ∘ f) (x ∘ f) (fun j => K (f j)) where
  rep j := r.rep (f j)
  size := r.size.reindex fun j : Σ k, K (f k) => ⟨f j.1,j.2⟩
  zero := r.zero.reindex f
  one := r.one.reindex f
  plus := r.plus.reindex fun j : Arguments (fun k => K (f k)) => ⟨f j.1,j.2⟩
  minus := r.minus.reindex fun j : Arguments (fun k => K (f k)) => ⟨f j.1,j.2⟩
  times := r.times.reindex fun j : Arguments (fun k => K (f k)) => ⟨f j.1,j.2⟩

end Scalar
end Sudoku.Frontier.Offset
