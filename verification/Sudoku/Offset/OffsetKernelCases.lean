import Sudoku.Offset.OffsetKernelInput
import Sudoku.Offset.OffsetNatBits

/-! Branches of a query must be selected by the input word. The predicates
on each block do not depend on a hidden index supplied by a caller. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F : ι → Type} {u h S J : ι → ℕ}

def branch {A D : Type} (a : A → Bits) (d : D → Bits) : A ⊕ D → Bits
  | .inl z => false :: a z
  | .inr z => true :: d z

theorem sumCases {A D : ι → Type} {a : Port A} {d : Port D}
    {z : ∀ i, A i ⊕ D i}
    (out : ∀ i, A i ⊕ D i → Bits)
    (hz : Fast B x (fun i => branch (a i) (d i) (z i)))
    (l : ∀ {κ : Type} (t : κ → ι) (y : ∀ j, A (t j)),
      Fast (B ∘ t) (x ∘ t) (fun j => a (t j) (y j)) →
      Fast (B ∘ t) (x ∘ t) (fun j => out (t j) (.inl (y j))))
    (r : ∀ {κ : Type} (t : κ → ι) (y : ∀ j, D (t j)),
      Fast (B ∘ t) (x ∘ t) (fun j => d (t j) (y j)) →
      Fast (B ∘ t) (x ∘ t) (fun j => out (t j) (.inr (y j)))) :
    Fast B x (fun i => out i (z i)) := by
  let g i := (z i).isRight
  have h : Fast B x (fun i => [g i]) := by
    apply (hz.bit (n := fun _ => 0) (Fast.const hz.1 (unary 0))).congr
    intro i
    unfold g
    cases z i <;> rfl
  apply h.test
  · let I := {i // g i = true}
    let t : I → ι := Subtype.val
    have e : ∀ j : I, ∃ a, z (t j) = .inr a := by
      intro j
      have : (z (t j)).isRight = true := j.property
      cases hn : z (t j) with
      | inl => rw [hn] at this; contradiction
      | inr y => exact ⟨y,rfl⟩
    choose y hy using e
    have v : Fast (B ∘ t) (x ∘ t) (fun j => d (t j) (y j)) := by
      apply ((hz.reindex t).tail).congr
      intro j
      simp only [Function.comp_apply,hy,branch,List.tail_cons]
    exact (r t y v).congr fun j => (congrArg (out (t j)) (hy j)).symm
  · let I := {i // g i = false}
    let t : I → ι := Subtype.val
    have e : ∀ j : I, ∃ a, z (t j) = .inl a := by
      intro j
      have : (z (t j)).isRight = false := j.property
      cases hn : z (t j) with
      | inr => rw [hn] at this; contradiction
      | inl y => exact ⟨y,rfl⟩
    choose y hy using e
    have v : Fast (B ∘ t) (x ∘ t) (fun j => a (t j) (y j)) := by
      apply ((hz.reindex t).tail).congr
      intro j
      simp only [Function.comp_apply,hy,branch,List.tail_cons]
    exact (l t y v).congr fun j => (congrArg (out (t j)) (hy j)).symm

theorem dirCases {p : Port P} {f : Port F} {z : ∀ i, Dir P F u h S J i}
    (out : ∀ i, Dir P F u h S J i → Bits)
    (hz : Fast B x (fun i => direction (p i) (f i) (z i)))
    (top : ∀ {κ : Type} (t : κ → ι)
      (y : ∀ j, TopDir (F (t j)) (u (t j)) (h (t j)) (S (t j)) (J (t j))),
      Fast (B ∘ t) (x ∘ t) (fun j => pair (f (t j) (y j).1) (slot (y j).2.val)) →
      Fast (B ∘ t) (x ∘ t) (fun j => out (t j) (.inl (.inl (y j)))))
    (bot : ∀ {κ : Type} (t : κ → ι)
      (y : ∀ j, BottomDir (P (t j)) (u (t j)) (h (t j)) (S (t j)) (J (t j))),
      Fast (B ∘ t) (x ∘ t) (fun j => pair (p (t j) (y j).1) (slot (y j).2.val)) →
      Fast (B ∘ t) (x ∘ t) (fun j => out (t j) (.inl (.inr (y j)))))
    (last : ∀ {κ : Type} (t : κ → ι)
      (y : ∀ j, F (t j) × Slots u h S J (t j)),
      Fast (B ∘ t) (x ∘ t) (fun j => pair (f (t j) (y j).1) (slot (y j).2)) →
      Fast (B ∘ t) (x ∘ t) (fun j => out (t j) (.inr (y j)))) :
    Fast B x (fun i => out i (z i)) := by
  let tE := fun i (y : TopDir (F i) (u i) (h i) (S i) (J i)) => pair (f i y.1) (slot y.2.val)
  let bE := fun i (y : BottomDir (P i) (u i) (h i) (S i) (J i)) => pair (p i y.1) (slot y.2.val)
  let lE := fun i (y : F i × Slots u h S J i) => pair (f i y.1) (slot y.2)
  have enc : Fast B x (fun i => branch (branch (tE i) (bE i)) (lE i) (z i)) := by
    apply hz.congr
    intro i
    rcases z i with (a|a)|a <;> rfl
  apply sumCases out enc _ last
  intro κ t y hy
  apply sumCases (fun j a => out (t j) (.inl a)) hy
  · exact fun a b v => top (t ∘ a) b v
  · exact fun a b v => bot (t ∘ a) b v
end
end Sudoku.Frontier.Offset.Kernel
