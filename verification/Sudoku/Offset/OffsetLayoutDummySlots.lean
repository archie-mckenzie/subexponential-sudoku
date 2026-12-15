import Sudoku.Offset.OffsetLayoutDummyBase

/-! The unused slots are numbered in increasing order, so indices belonging
to one bin remain within a block of at most its tag count. -/
namespace Sudoku.Frontier.Offset.Layout.Dummy
open Finset
noncomputable section

section
variable {t z d p : ℕ} (f : Fin t ↪ Fin z × Fin d)

def vacant : Finset (Fin (z*d)) :=
  (univ.image fun j => finProdFinEquiv (f j))ᶜ

theorem vacant_size (h : t + p = z*d) : (vacant f).card = p := by
  have hi : Function.Injective (fun j => finProdFinEquiv (f j)) :=
    finProdFinEquiv.injective.comp f.injective
  rw [vacant,card_compl,card_image_of_injective _ hi,card_univ,
    Fintype.card_fin,Fintype.card_fin]
  omega

variable (h : t + p = z*d)

def pos := (vacant f).orderEmbOfFin (vacant_size f h)

def fill : (Fin t ⊕ Fin p) ≃ Fin z × Fin d := by
  let g := fun i => finProdFinEquiv.symm (pos f h i)
  have dis (i : Fin t) (j : Fin p) : f i ≠ g j := by
    have m := orderEmbOfFin_mem (vacant f) (vacant_size f h) j
    apply fun he => (mem_compl.mp m) (mem_image.mpr ⟨i,mem_univ _,?_⟩)
    rw [he]
    exact finProdFinEquiv.apply_symm_apply _
  refine Equiv.ofBijective (Sum.elim (fun i => f i) g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · rintro (i | i) (j | j) eq
    · exact congrArg Sum.inl (f.injective eq)
    · exact (dis i j eq).elim
    · exact (dis j i eq.symm).elim
    · exact congrArg Sum.inr ((pos f h).injective (finProdFinEquiv.symm.injective eq))
  · simpa using h

theorem fill_inl (j : Fin t) : fill f h (.inl j) = f j := rfl

theorem fill_inr (j : Fin p) :
    fill f h (.inr j) = finProdFinEquiv.symm (pos f h j) := rfl

theorem fill_bound (a b : Fin p)
    (eq : (fill f h (.inr a)).1 = (fill f h (.inr b)).1) :
    a.val ≤ b.val + d := by
  by_cases l : b ≤ a
  · have s := spread (pos f h) b a l
    have hpos (j : Fin p) : (pos f h j).val =
        (fill f h (.inr j)).2.val + d * (fill f h (.inr j)).1.val := by
      change (pos f h j).val = (finProdFinEquiv (fill f h (.inr j))).val
      rw [fill_inr, Equiv.apply_symm_apply]
    rw [hpos a,hpos b,eq] at s
    have k := (fill f h (.inr a)).2.isLt
    omega
  · omega
end

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {t z d p : ι → ℕ}

def record {z d : ℕ} (s : Fin z × Fin d) := pair (unary s.1.val) (unary s.2.val)

theorem fast_slots (f : ∀ i, Fin (t i) ↪ Fin (z i) × Fin (d i))
    (ht : Fast B x (fun i => unary (t i)))
    (hz : Fast B x (fun i => unary (z i)))
    (hd : Fast B x (fun i => unary (d i)))
    (hf : Fast B x (fun i => vec (t i) (fun j => record (f i j))))
    (hs : ∀ i, t i + p i = z i * d i) :
    Fast B x (fun i => vec (p i) (fun j => record (fill (f i) (hs i) (.inr j)))) := by
  let I := Σ i, Fin (z i * d i)
  let π : I → ι := Sigma.fst
  have u := context (hz.mul hd)
  have D := u.fst.trans (hd.reindex π)
  have T := u.fst.trans (ht.reindex π)
  refine compact (fun i => vacant (f i)) (fun i => vacant_size _ (hs i))
    (fun _ k => record (finProdFinEquiv.symm k)) (hz.mul hd) ?_
    ((u.snd.div D).pair (u.snd.mod D))
  let J := Σ a : I, Fin (t a.1)
  let ρ : J → I := Sigma.fst
  have v := context T
  have F := v.fst.trans ((u.fst.trans (hf.reindex π)).reindex ρ)
  have R := F.get (j := fun j : J => j.2) v.snd
  have e := (R.snd.add ((v.fst.trans (D.reindex ρ)).mul R.fst)).natEq v.fst.snd
  let test := fun (a : I) (j : Fin (t a.1)) =>
    decide ((finProdFinEquiv (f a.1 j)).val = a.2.val)
  apply (Fast.anyFin test T e).not.congr
  intro j
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [test,vacant, Fin.ext_iff]

end
end Sudoku.Frontier.Offset.Layout.Dummy
