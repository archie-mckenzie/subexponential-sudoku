import Sudoku.Offset.OffsetScalarPull
import Sudoku.Offset.OffsetScalarOps
import Sudoku.Offset.OffsetTest
import Sudoku.Offset.SimplexCallExplicit

/-! A uniform indexing interface for variable finite sets. Only access in
the forward direction is assumed. The inverse is a bounded search. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexTaperShellPoly SimplexCall
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A K : ι → Type} [∀ i, Fintype (A i)] [∀ i, CommRing (K i)]

def word {u} (w : Word u) := vec u (fun j => [w j])
def key {h S J} (k : Key h S J) := vec h (fun j => unary (powers k j))
def slot {u h S J} (s : Slot u h S J) := pair (word s.1) (key s.2)

def direction {u h S J} {P F : Type} (p : P → Bits) (f : F → Bits) :
    Directions P F u h S J → Bits
  | .inl (.inl (t,z)) => false :: false :: pair (f t) (slot z.val)
  | .inl (.inr (t,z)) => false :: true :: pair (p t) (slot z.val)
  | .inr (t,z) => true :: pair (f t) (slot z)

structure Domain (B : ι → ℕ) (x : ι → Bits) (A : ι → Type) [∀ i, Fintype (A i)] where
  rep : ∀ i, A i → Bits
  inj : ∀ i, Function.Injective (rep i)
  enum : ∀ i, Fin (Fintype.card (A i)) ≃ A i
  card : Fast B x (fun i => unary (Fintype.card (A i)))
  atIdx : Fast (fun j : Σ i, Fin (Fintype.card (A i)) => B j.1)
    (fun j => pair (x j.1) (unary j.2.val)) (fun j => rep j.1 (enum j.1 j.2))

abbrev Mat (r : Scalar B x K) (d : Domain B x A) (M : ∀ i, Matrix (A i) (A i) (K i)) :=
  Fast (fun j : Arguments A => B j.1) (operands x d.rep)
    (fun j => r.rep j.1 (M j.1 j.2.1 j.2.2))

namespace Domain
variable (d : Domain B x A)

theorem size : Small (fun j : Σ i, A i => B j.1) (fun j => (d.rep j.1 j.2).length) := by
  have h := d.atIdx.length.reindex (fun j : Σ i, A i =>
    (⟨j.1,(d.enum j.1).symm j.2⟩ : Σ i, Fin (Fintype.card (A i))))
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h

def reindex {κ : Type} (f : κ → ι) :
    Domain (B ∘ f) (x ∘ f) (fun j => A (f j)) where
  rep j := d.rep (f j)
  inj j := d.inj (f j)
  enum j := d.enum (f j)
  card := d.card.reindex f
  atIdx := d.atIdx.reindex fun j : Σ l, Fin (Fintype.card (A (f l))) => ⟨f j.1, j.2⟩

def change {y : ι → Bits} (h : Fast B y x) : Domain B y A where
  rep := d.rep
  inj := d.inj
  enum := d.enum
  card := h.trans d.card
  atIdx := by
    let I := Σ i, Fin (Fintype.card (A i))
    let π : I → ι := fun j => j.1
    have s : Small (B ∘ π) (fun j => (unary j.2.val).length) := by
      simp only [unary_length]
      exact (d.card.small.reindex π).mono (fun j => j.2.isLt.le)
    have t := Fast.refl ((h.1.reindex π).pair s)
    exact ((t.fst.trans (h.reindex π)).pair t.snd).trans d.atIdx

def pull {κ : Type} (f : κ → ι) {y : κ → Bits} (h : Fast (B ∘ f) y (x ∘ f)) :
    Domain (B ∘ f) y (fun j => A (f j)) := (d.reindex f).change h

theorem self :
    Fast (fun j : Arguments A => B j.1) (operands x d.rep) (operands x d.rep) := by
  have a := d.size.reindex (fun j : Arguments A => (⟨j.1,j.2.1⟩ : Σ i, A i))
  have b := d.size.reindex (fun j : Arguments A => (⟨j.1,j.2.2⟩ : Σ i, A i))
  exact Fast.refl ((d.card.1.reindex (fun j : Arguments A => j.1)).pair (a.pair b))

end Domain

namespace Mat
variable {r : Scalar B x K} {d : Domain B x A} {M : ∀ i, Matrix (A i) (A i) (K i)}

theorem get {z w : ∀ i, A i} (hm : Mat r d M) (hz : Fast B x (fun i => d.rep i (z i)))
    (hw : Fast B x (fun i => d.rep i (w i))) : r.Has (fun i => M i (z i) (w i)) :=
  ((Fast.refl hz.1).pair (hz.pair hw)).trans (hm.reindex fun i => ⟨i,z i,w i⟩)

theorem pull {κ : Type} (hm : Mat r d M) (f : κ → ι) {y : κ → Bits}
    (h : Fast (B ∘ f) y (x ∘ f)) :
    Mat (r.pull f h) (d.pull f h) (fun i => M (f i)) := by
  let D := d.pull f h
  let J := Arguments (fun i => A (f i))
  have m := D.self
  exact ((m.fst.trans (h.reindex (fun j : J => j.1))).pair m.snd).trans
    (hm.reindex fun j : J => ⟨f j.1,j.2⟩)
end Mat
end
end Sudoku.Frontier.Offset.Kernel
