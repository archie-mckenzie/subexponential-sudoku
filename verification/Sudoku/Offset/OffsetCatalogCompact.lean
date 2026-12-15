import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetTest

/-! Stable compaction of a finite catalogue. Scan the physical addresses in
increasing order, emitting a single frame for each legal address. The
abstract equivalence only specifies this order. -/
namespace Sudoku.Frontier.OffsetCatalog
open Offset
open scoped Classical

private theorem ordered {A : Type} [Fintype A] {n : ℕ} (k : A ↪ Fin n) :
    ∃ e : Fin (Fintype.card A) ≃ A,
      (List.finRange n).filter (fun j => decide (j ∈ Set.range k)) =
        (List.finRange (Fintype.card A)).map (fun j => k (e j)) := by
  let l := (List.finRange n).filter (fun j => decide (j ∈ Set.range k))
  have nd : l.Nodup := (List.nodup_finRange _).filter _
  have mem (j : Fin n) : j ∈ l ↔ j ∈ Set.range k := by simp [l]
  have hcard : l.length = Fintype.card A := by
    have eq : l.toFinset = Finset.univ.image k := by ext j; simp [mem, Set.mem_range]
    rw [← List.toFinset_card_of_nodup nd, eq, Finset.card_image_of_injective _ k.injective,
      Finset.card_univ]
  have values (j : Fin (Fintype.card A)) : ∃ a, k a = l.get (j.cast hcard.symm) :=
    (mem _).mp (List.get_mem _ _)
  choose f hf using values
  have inj : Function.Injective f := by
    intro i j h
    have eq := congrArg k h
    rw [hf,hf] at eq
    exact Fin.ext (congrArg (@Fin.val l.length) ((List.nodup_iff_injective_get.mp nd) eq))
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,Fintype.card_fin _⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  change l = (List.finRange (Fintype.card A)).map (fun j => k (f j))
  apply List.ext_getElem (by simp [hcard])
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_finRange, hf]
  rfl

private theorem filter_emit {α : Type} (p : α → Bool) (f : α → Bits) (l : List α) :
    l.flatMap (fun j => if p j then f j else []) = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

theorem compact {ι : Type} {B n : ι → ℕ} {x : ι → Bits} {A : ι → Type} [∀ i,Fintype (A i)]
    (key : ∀ i, A i ↪ Fin (n i)) (hn : Fast B x (fun i => unary (n i)))
    (hp : Fast (fun j : Σ i, Fin (n i) => B j.1) (fun j => pair (x j.1) (unary j.2.val))
      (fun j => [decide (j.2 ∈ Set.range (key j.1))])) :
    ∃ e : ∀ i, Fin (Fintype.card (A i)) ≃ A i,
      Fast B x (fun i => unary (Fintype.card (A i))) ∧
      Fast (fun j : Σ i, Fin (Fintype.card (A i)) => B j.1)
        (fun j => pair (x j.1) (unary j.2.val))
        (fun j => unary (key j.1 (e j.1 j.2)).val) := by
  choose e he using fun i => ordered (key i)
  let p i (j : Fin (n i)) := decide (j ∈ Set.range (key i))
  have hc : Fast B x (fun i => unary (Fintype.card (A i))) := by
    apply (Fast.countFin p hn hp).congr
    intro i
    have eq : Finset.univ.filter (fun j => p i j = true) = Finset.univ.image (key i) := by
      ext j
      simp [p,Set.mem_range]
    rw [eq,Finset.card_image_of_injective _ (key i).injective, Finset.card_univ]
  refine ⟨e,hc,?_⟩
  let f i j := unary (key i (e i j)).val
  have ht : Fast B x (fun i => vec (Fintype.card (A i)) (f i)) := by
    have empty := Fast.const hp.1 []
    have emit := hp.cond ((Fast.refl hp.1).snd.pair empty) empty
    apply (Fast.tabFin (fun i j => if p i j then pair (unary j.val) [] else []) hn emit).congr
    intro i
    rw [filter_emit (p i) (fun j => pair (unary j.val) []), show _ = _ from he i,
      List.flatMap_map]
    rfl
  let J := Σ i, Fin (Fintype.card (A i))
  let π : J → ι := fun j => j.1
  let z := fun j : J => pair (x j.1) (unary j.2.val)
  have size : Small (B ∘ π) (fun j : J => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hc.small.reindex π).mono fun j => j.2.isLt.le
  have h : Fast (B ∘ π) z z := Fast.refl ((hc.1.reindex π).pair size)
  exact Fast.get (f := fun j : J => f j.1) (j := fun j => j.2)
    (h.fst.trans (ht.reindex π)) h.snd

end Sudoku.Frontier.OffsetCatalog
