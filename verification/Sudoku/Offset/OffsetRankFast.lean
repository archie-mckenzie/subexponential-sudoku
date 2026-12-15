import Sudoku.Offset.OffsetRank
import Sudoku.Offset.OffsetNatBits
import Sudoku.Offset.OffsetTest

/-! Arithmetic on explicit finite numberings. Sizes, ranks and positions
are unary words. The sum eliminator runs only the applicable handler. -/
namespace Sudoku.Frontier.Offset.Rank

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A C : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
  (e : ∀ i, Enum (A i)) (f : ∀ i, Enum (C i))

theorem prod_card (ha : Fast B x (fun i => unary (Fintype.card (A i))))
    (hc : Fast B x (fun i => unary (Fintype.card (C i)))) :
    Fast B x (fun i => unary (Fintype.card (A i × C i))) :=
  (ha.mul hc).congr fun i => by rw [Fintype.card_prod]

theorem sum_card (ha : Fast B x (fun i => unary (Fintype.card (A i))))
    (hc : Fast B x (fun i => unary (Fintype.card (C i)))) :
    Fast B x (fun i => unary (Fintype.card (A i ⊕ C i))) :=
  (ha.add hc).congr fun i => by rw [Fintype.card_sum]

theorem bool_encode {v : ι → Bool} (hv : Fast B x (fun i => [v i])) :
    Fast B x (fun i => unary (bool.symm (v i)).val) := by
  apply (hv.cond (Fast.const hv.1 (unary 1)) (Fast.const hv.1 (unary 0))).congr
  intro i
  cases v i <;> rfl

theorem bool_decode {v : ι → Bool} (hv : Fast B x (fun i => unary (bool.symm (v i)).val)) :
    Fast B x (fun i => [v i]) := by
  apply (hv.natEq (Fast.const hv.1 (unary 1))).congr
  intro i
  cases v i <;> rfl

theorem pair {v : ∀ i, A i} {w : ∀ i, C i}
    (hv : Fast B x (fun i => unary ((e i).symm (v i)).val))
    (hw : Fast B x (fun i => unary ((f i).symm (w i)).val))
    (hc : Fast B x (fun i => unary (Fintype.card (C i)))) :
    Fast B x (fun i => unary ((prod (e i) (f i)).symm (v i,w i)).val) :=
  hw.add (hc.mul hv)

theorem fst {u : ∀ i, A i × C i}
    (hp : Fast B x (fun i => unary ((prod (e i) (f i)).symm (u i)).val))
    (hc : Fast B x (fun i => unary (Fintype.card (C i)))) :
    Fast B x (fun i => unary ((e i).symm (u i).1).val) :=
  (hp.div hc).congr fun _ => congrArg unary (prod_fst ..)

theorem snd {u : ∀ i, A i × C i}
    (hp : Fast B x (fun i => unary ((prod (e i) (f i)).symm (u i)).val))
    (hc : Fast B x (fun i => unary (Fintype.card (C i)))) :
    Fast B x (fun i => unary ((f i).symm (u i).2).val) :=
  (hp.mod hc).congr fun _ => congrArg unary (prod_snd ..)

theorem inl {v : ∀ i, A i}
    (hv : Fast B x (fun i => unary ((e i).symm (v i)).val)) :
    Fast B x (fun i => unary ((sum (e i) (f i)).symm (.inl (v i))).val) := hv

theorem inr {w : ∀ i, C i}
    (hw : Fast B x (fun i => unary ((f i).symm (w i)).val))
    (ha : Fast B x (fun i => unary (Fintype.card (A i)))) :
    Fast B x (fun i => unary ((sum (e i) (f i)).symm (.inr (w i))).val) := ha.add hw

theorem sumCases {z : ∀ i, A i ⊕ C i} {out : ι → Bits}
    (hz : Fast B x (fun i => unary ((sum (e i) (f i)).symm (z i)).val))
    (ha : Fast B x (fun i => unary (Fintype.card (A i))))
    (left : ∀ {κ : Type} (π : κ → ι) (a : ∀ j, A (π j)), (∀ j, z (π j) = .inl (a j)) →
      Fast (B ∘ π) (x ∘ π) (fun j => unary ((e (π j)).symm (a j)).val) →
      Fast (B ∘ π) (x ∘ π) (out ∘ π))
    (right : ∀ {κ : Type} (π : κ → ι) (c : ∀ j, C (π j)), (∀ j, z (π j) = .inr (c j)) →
      Fast (B ∘ π) (x ∘ π) (fun j => unary ((f (π j)).symm (c j)).val) →
      Fast (B ∘ π) (x ∘ π) (out ∘ π)) :
    Fast B x out := by
  let t := fun i => decide (((sum (e i) (f i)).symm (z i)).val < Fintype.card (A i))
  apply (hz.lt ha).test
  · let J := {i : ι // t i = true}
    have someA (j : J) : ∃ a, z j.val = .inl a := by
      have h := of_decide_eq_true j.property
      cases h' : z j.val with
      | inl a => exact ⟨a,rfl⟩
      | inr c => rw [h',sum_inr] at h; omega
    choose a eq using someA
    apply left (fun j : J => j.val) a eq
    exact (hz.reindex (fun j : J => j.val)).congr fun j => by
      simp only [Function.comp_apply,eq,sum_inl]
  · let J := {i : ι // t i = false}
    have someC (j : J) : ∃ c, z j.val = .inr c := by
      have h := of_decide_eq_false j.property
      cases h' : z j.val with
      | inl a => rw [h',sum_inl] at h; exact (h ((e j.val).symm a).isLt).elim
      | inr c => exact ⟨c,rfl⟩
    choose c eq using someC
    apply right (fun j : J => j.val) c eq
    exact ((hz.sub ha).reindex (fun j : J => j.val)).congr fun j => by
      simp only [Function.comp_apply,eq,sum_inr,Nat.add_sub_cancel_left]

end Sudoku.Frontier.Offset.Rank
