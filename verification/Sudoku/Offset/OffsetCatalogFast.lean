import Sudoku.Offset.OffsetCatalogDigits
import Sudoku.Offset.OffsetCatalogBand
import Sudoku.Offset.OffsetCatalogCompact

/-! Compile a single owner catalogue as a scan of an integer interval,
discarding precisely the entries with an illegal band. Retained indices
are compacted to the range of the actual option count. -/
namespace Sudoku.Frontier.OffsetCatalog
open Offset OffsetPre InputIndices SimplexBandCatalog
open DigitMask (blank)
open scoped Classical
noncomputable section
variable {ι : Type} {T b u : ι → ℕ} {x w : ι → Bits}
    {s : ∀ i, Site (b i) (u i)}

def space (b u : ℕ) := (b^2)^((b / 2^u + 1) * b^3)

structure Access (T : ι → ℕ) (x : ι → Bits) (s : ∀ i, Site (b i) (u i)) where
  hb : Fast T x (fun i => unary (b i))
  words : Fast T x (fun i => unary (2^u i))
  rank : Fast T x (fun i => unary (s i).r.val)
  bound : Small T (fun i => space (b i) (u i))

namespace Access
variable (a : Access T x s)
include a

theorem bands : Fast T x (fun i => unary (s i).bands) :=
  let one := Fast.const a.hb.1 (unary 1)
  (((a.hb.sub one).sub a.rank).div a.words).add one

theorem span : Fast T x (fun i => unary (s i).span) := by
  refine (a.hb.pow 2).powVar (a.bands.mul (a.hb.pow 3)) (a.bound.mono fun i => ?_)
  have h := (s i).enough
  have bp : 0 < b i := lt_of_lt_of_le (by positivity) h
  exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _ (s i).bands_le)

theorem pull {κ : Type} (f : κ → ι) {y : κ → Bits} (c : Fast (T ∘ f) y (x ∘ f)) :
    Access (T ∘ f) y (b := b ∘ f) (u := u ∘ f) (fun j => s (f j)) :=
  ⟨c.trans (a.hb.reindex f), c.trans (a.words.reindex f), c.trans (a.rank.reindex f),
   a.bound.reindex f⟩

theorem digit {p : ∀ i, Fin (s i).span} {j : ∀ i, Fin (s i).bands}
    {z : ∀ i, Fin (b i) × Col (b i)}
    (hp : Fast T x (fun i => unary (p i).val))
    (hj : Fast T x (fun i => unary (j i).val))
    (hr : Fast T x (fun i => unary (z i).1.val))
    (hc : Fast T x (fun i => unary (coordEquiv (b i) (z i).2).val)) :
    Fast T x (fun i => unary (coordEquiv (b i) ((s i).raw (p i) (j i) (z i))).val) := by
  let q := a.hb.pow 2
  have addr := (hc.add (q.mul hr)).add ((a.hb.pow 3).mul hj)
  have h := a.span.small.mono (y := fun i =>
      (b i^2)^((s i).position (j i,z i)).val) (fun i => by
    have t := (s i).enough
    have bp : 0 < b i := lt_of_lt_of_le (by positivity) t
    exact Nat.pow_le_pow_right (by positivity) ((s i).position (j i,z i)).isLt.le)
  apply ((hp.div (q.powVar addr h)).mod q).congr
  intro i
  rw [Site.raw_digit]
  rfl

theorem valid {p : ∀ i, Fin (s i).span} {j : ∀ i, Fin (s i).bands}
    (hw : Fast T x w) (hl : ∀ i, (w i).length = (b i)^6)
    (hp : Fast T x (fun i => unary (p i).val))
    (hj : Fast T x (fun i => unary (j i).val)) :
    Fast T x (fun i => [decide (SimplexBandCatalog.valid (blank (b i)) ∅ ∅
      (start (b i) (w i)) ((s i).row (j i)) ((s i).raw (p i) (j i)))]) := by
  let D := Σ i, Fin (b i) × Col (b i)
  let f : D → ι := Sigma.fst
  let z := fun t : D => pair (x t.1)
      (pair (unary t.2.1.val) (unary (coordEquiv (b t.1) t.2.2).val))
  have hr : Small (T ∘ f) (fun t => (unary t.2.1.val).length) :=
    (a.hb.small.reindex f).mono (fun t => by rw [unary_length]; exact t.2.1.isLt.le)
  have hc : Small (T ∘ f) (fun t => (unary (coordEquiv (b t.1) t.2.2).val).length) :=
    ((a.hb.small.pow 2).reindex f).mono (fun t => by rw [unary_length]; exact (coordEquiv _ _).isLt.le)
  have hz : Fast (T ∘ f) z z := Fast.refl ((a.hb.1.reindex f).pair (hr.pair hc))
  exact validFast _ a.hb hw hl (a.rank.add (a.words.mul hj))
    ((a.pull f hz.fst).digit (p := fun t => p t.1) (j := fun t => j t.1) (z := fun t => t.2)
      (hz.fst.trans (hp.reindex f)) (hz.fst.trans (hj.reindex f)) hz.snd.fst hz.snd.snd)

theorem membership {p : ∀ i, Fin (s i).span}
    (hw : Fast T x w) (hl : ∀ i, (w i).length = (b i)^6)
    (hp : Fast T x (fun i => unary (p i).val)) :
    Fast T x (fun i => [decide (p i ∈ Set.range ((s i).key (w i)))]) := by
  let f := fun t : Σ i, Fin (s i).bands => t.1
  have inpt := indexed_input a.bands
  have ok := (a.pull f inpt.fst).valid (p := fun t => p t.1) (j := fun t => t.2)
    (inpt.fst.trans (hw.reindex f)) (fun t => hl t.1)
    (inpt.fst.trans (hp.reindex f)) inpt.snd
  apply (Fast.allFin (fun i j => decide (SimplexBandCatalog.valid (blank (b i)) ∅ ∅
      (start (b i) (w i)) ((s i).row j) ((s i).raw (p i) j))) a.bands ok).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Site.key_iff]

theorem catalog (hw : Fast T x w) (hl : ∀ i, (w i).length = (b i)^6) :
    ∃ e : ∀ i, Fin (Fintype.card ((s i).Options (w i))) ≃ (s i).Options (w i),
      Fast T x (fun i => unary (Fintype.card ((s i).Options (w i)))) ∧
      Fast (fun t : Σ i, Fin (Fintype.card ((s i).Options (w i))) => T t.1)
        (fun t => pair (x t.1) (unary t.2.val))
        (fun t => unary ((s t.1).key (w t.1) (e t.1 t.2)).val) := by
  let f := fun t : Σ i, Fin (s i).span => t.1
  have inpt := indexed_input a.span
  exact compact (fun i => (s i).key (w i)) a.span
    ((a.pull f inpt.fst).membership (p := fun t => t.2)
      (inpt.fst.trans (hw.reindex f)) (fun t => hl t.1) inpt.snd)
end Access

end
end Sudoku.Frontier.OffsetCatalog
