import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn

/-! Number a family in the order produced by its enumerator. When the
number of colourings varies between subsets, concatenating the fibres
still visits every dependent pair exactly once. -/
namespace Sudoku.Frontier.Offset.Border

section
variable {A : Type} [Fintype A] (l : List A) (hd : l.Nodup) (hc : ∀ a, a ∈ l)

noncomputable def byList : Fin (Fintype.card A) ≃ A :=
  let e := Equiv.ofBijective l.get
    ⟨List.nodup_iff_injective_get.mp hd,fun a => List.get_of_mem (hc a)⟩
  (finCongr ((Fintype.card_congr e).symm.trans (Fintype.card_fin _))).trans e

theorem map_byList : List.ofFn (byList l hd hc) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn, ← Fintype.card_congr (byList l hd hc), Fintype.card_fin]
    exact (Fintype.card_congr (Equiv.ofBijective l.get
      ⟨List.nodup_iff_injective_get.mp hd,fun a => List.get_of_mem (hc a)⟩)).symm.trans
      (Fintype.card_fin _)
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl
end

section
variable {A : Type} {R : A → Type} [∀ a, Fintype (R a)] (l : List A)
  (e : ∀ a, Fin (Fintype.card (R a)) ≃ R a)

def bindEnum : List (Σ a, R a) :=
  l.flatMap fun a => List.ofFn fun j => Sigma.mk a (e a j)

theorem bindEnum_nodup (hd : l.Nodup) : (bindEnum l e).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => List.nodup_ofFn_ofInjective ?_,hd.imp ?_⟩
  · intro i j h
    exact (e a).injective (by simpa using h)
  · intro a b h z ha hb
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
    exact h (congrArg Sigma.fst (hi.trans hj.symm))

theorem bindEnum_complete (hc : ∀ a, a ∈ l) (a : Σ a, R a) : a ∈ bindEnum l e := by
  exact List.mem_flatMap.mpr ⟨a.1,hc _,List.mem_ofFn.mpr
    ⟨(e a.1).symm a.2,by rw [Equiv.apply_symm_apply]⟩⟩
end

end Sudoku.Frontier.Offset.Border
