import Sudoku.Offset.OffsetKernelIndex

/-! Restrict an enumerated domain to the positions selected by a uniform
predicate. The machine scans the source domain for each output query. -/
namespace Sudoku.Frontier.Offset.Kernel
noncomputable section

section Enumeration
variable {α : Type} [Fintype α]
    (e : Fin (Fintype.card α) ≃ α) (p : α → Bool)

private def selected := ((List.finRange _).map e).filter p

private theorem selected_mem (a : α) : a ∈ selected e p ↔ p a = true := by
  have h : a ∈ (List.finRange _).map e :=
    List.mem_map.mpr ⟨e.symm a, by simp, e.apply_symm_apply _⟩
  exact List.mem_filter.trans (and_iff_right h)

private def selectedEquiv :
    Fin (selected e p).length ≃ {a : α // p a = true} := by
  classical
  have h : (selected e p).Nodup := ((List.nodup_finRange _).map e.injective).filter _
  exact (List.Nodup.getEquiv _ h).trans (Equiv.subtypeEquivRight (selected_mem e p))

private theorem selected_size :
    (selected e p).length = Fintype.card {a : α // p a = true} := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (selectedEquiv e p)

/-- The order is exactly the subsequence selected by the predicate. -/
def filterEnum :
    Fin (Fintype.card {a : α // p a = true}) ≃ {a : α // p a = true} :=
  (finCongr (selected_size e p).symm).trans (selectedEquiv e p)

theorem filterEnum_order :
    (List.finRange _).map (fun i => (filterEnum e p i).val) =
      ((List.finRange _).map e).filter p := by
  change _ = selected e p
  apply List.ext_getElem (by rw [List.length_map,List.length_finRange,selected_size])
  intro j ha hb
  rw [List.getElem_map,List.getElem_finRange]
  rfl

omit [Fintype α] in
private theorem emit (f : α → Bits) (l : List α) :
    l.flatMap (fun a => if p a then f a else []) = (l.filter p).flatMap f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h,ih]

private theorem emit_enum (f : α → Bits) :
    (List.finRange _).flatMap (fun j => if p (e j) then f (e j) else []) =
    (List.finRange _).flatMap (fun j => f (filterEnum e p j).val) := by
  have h := emit p f ((List.finRange _).map e)
  rw [← filterEnum_order e p,List.flatMap_map,List.flatMap_map] at h
  exact h
end Enumeration

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {A : ι → Type} [∀ i, Fintype (A i)]

namespace Domain
variable (d : Domain B x A) (p : ∀ i, A i → Bool)
    (hp : Fast (fun j : Σ i, A i => B j.1)
      (fun j => pair (x j.1) (d.rep j.1 j.2)) (fun j => [p j.1 j.2]))

include hp in
private theorem emitFast (f : ∀ i, A i → Bits)
    (hf : Fast (fun j : Σ i, Fin (Fintype.card (A i)) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => f j.1 (d.enum j.1 j.2))) :
    Fast B x (fun i => (List.finRange _).flatMap
      (fun j => f i (filterEnum (d.enum i) (p i) j).val)) := by
  have w := Fast.refl d.atIdx.1
  have test := (w.fst.pair d.atIdx).trans (hp.reindex
    (fun j : Σ i, Fin (Fintype.card (A i)) => ⟨j.1,d.enum j.1 j.2⟩))
  exact (Fast.tabFin (fun i j => if p i (d.enum i j) then f i (d.enum i j) else [])
    d.card (test.cond hf (Fast.const w.1 []))).congr fun i => emit_enum _ _ _

private theorem pulses {α : Type} (l : List α) :
    l.flatMap (fun _ => [true]) = unary l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih,unary,List.replicate_succ]

include hp in
theorem filteredCard : Fast B x (fun i => unary (Fintype.card {a : A i // p i a = true})) :=
  (d.emitFast p hp (fun _ _ => [true]) (Fast.const d.atIdx.1 [true])).congr
    (fun _ => by rw [pulses,List.length_finRange])

def filter : Domain B x (fun i => {a : A i // p i a = true}) where
  rep i a := d.rep i a.val
  inj i := (d.inj i).comp Subtype.val_injective
  enum i := filterEnum (d.enum i) (p i)
  card := d.filteredCard p hp
  atIdx := by
    let J := Σ i, Fin (Fintype.card {a : A i // p i a = true})
    let π : J → ι := fun j => j.1
    have card := d.filteredCard p hp
    let f i j := d.rep i (filterEnum (d.enum i) (p i) j).val
    have all : Fast B x (fun i => vec _ (f i)) :=
      d.emitFast p hp (fun i a => pair (d.rep i a) [])
        (d.atIdx.pair (Fast.const d.atIdx.1 []))
    have s : Small (B ∘ π) (fun j => (unary j.2.val).length) := by
      simp only [unary_length]
      exact (card.small.reindex π).mono (fun j => j.2.isLt.le)
    have w := Fast.refl ((card.1.reindex π).pair s)
    exact Fast.get (f := fun j : J => f j.1) (j := fun j : J => j.2)
      (w.fst.trans (all.reindex π)) w.snd

end Domain
end
end Sudoku.Frontier.Offset.Kernel
