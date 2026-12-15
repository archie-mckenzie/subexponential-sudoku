import Sudoku.Offset.SimplexOffsetNative
import Sudoku.Offset.SimplexOffsetDegrees

/-! A complete routing certificate at a sparse board leaf. -/
namespace Sudoku.Frontier.SimplexOffset.Routing

open Finset Polynomial SimplexOffsetBits CauchyJoin ThirdDigitJoin
open SimplexTaperRecovery (padded)
open scoped Classical
noncomputable section

variable {b u K B H : ℕ} {P A : Type} [Fintype P]

/-- All catalogue and deletion queries on a fixed sparse mask share one
choice of packets and one target permutation. -/
structure Prepared (d : Routing (Cell b ⊕ P) A u K B H) (E : Finset (Candidate b)) : Prop where
  full : Function.Surjective d.f
  labels : ∀ c : Cell b, d.owner (.inl c) = SimplexOffsetDegrees.label (Word u) c.1.1
  balanced : ∀ x, (univ.filter fun i => d.owner i = x).card = K^2 * B / 2^u
  routed : ∀ f : Completion b, candidateSet f ⊆ E → d.supported (padded P f)

theorem prepare [DecidableEq A] (E : Finset (Candidate b))
    (owners : Cell b ⊕ P → Finset (Word u)) (owner : Cell b ⊕ P → Word u)
    (f : (Cell b ⊕ P) ≃ Slot A u K B)
    (code : (Word u × A) ↪ Fin K)
    (load : ∀ x z, (univ.filter fun t => x ∈ owners t ∧ (f t).1 = z).card ≤ H)
    (balanced : ∀ x, (univ.filter fun i => owner i = x).card = K^2 * B / 2^u)
    (routed : ∀ v : Completion b, candidateSet v ⊆ E →
      ∀ i, owner i ∈ owners (padded P v i))
    (labels : ∀ c : Cell b, owner (.inl c) = SimplexOffsetDegrees.label (Word u) c.1.1) :
    ∃ d : Routing (Cell b ⊕ P) A u K B H, d.Prepared E ∧ d.code = code := by
  obtain ⟨d,ho,hs,hf,hc⟩ := of_load owner owners f.toEmbedding code load
  refine ⟨d,⟨?_,?_,?_,?_⟩,hc⟩
  · rw [hf]
    exact f.surjective
  · rwa [ho]
  · rwa [ho]
  · unfold supported
    rwa [ho,hs]

variable {d : Routing (Cell b ⊕ P) A u K B H} {E : Finset (Candidate b)}

theorem Prepared.covers (h : d.Prepared E) (board : Board b) (R U : Finset (Candidate b)) :
    d.covers board R U E :=
  fun f hf => h.routed f hf.2.2.1

/-- Each valid row depends only on its own request. -/
theorem Prepared.local_form (h : d.Prepared E)
    {v w : Completion b} (hv : candidateSet v ⊆ E) (hw : candidateSet w ⊆ E)
    (i : Cell b ⊕ P) (same : padded P v i = padded P w i) :
    d.form v i = d.form w i := by
  have he : d.pick _ (h.routed v hv) i = d.pick _ (h.routed w hw) i := by
    have aux (a a' : Cell b ⊕ P) (ha : d.owner i ∈ d.owners a)
        (ha' : d.owner i ∈ d.owners a') (eq : a = a') :
        (⟨a,d.owner i,ha⟩ : SimplexOffsetPacking.Request d.owners) = ⟨a',d.owner i,ha'⟩ := by
      subst a'
      rfl
    exact aux _ _ _ _ same
  funext j
  simp only [form,root,dite_eq_left (h.routed v hv),dite_eq_left (h.routed w hw),
    Buckets.matrix,Matrix.of_apply,he]

theorem Prepared.correct [DecidableEq P] (h : d.Prepared E)
    (board : Board b) (R U : Finset (Candidate b)) :
    let out := SimplexOffsetRecovery.recover board R U E d.primary d.secondary d.form
    (∀ f, out.1 = some f → Joint board R U f ∧ candidateSet f ⊆ E) ∧
    (out.1.isSome = true ↔ ∃ f, Joint board R U f ∧ candidateSet f ⊆ E) ∧
    out.2 ≤ 1 + b^6 :=
  d.correct board R U E (h.covers board R U)

end
end Sudoku.Frontier.SimplexOffset.Routing
