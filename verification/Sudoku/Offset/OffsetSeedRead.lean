import Sudoku.Offset.OffsetSeedPlan

/-! Reading the two precisions, the active words and the local option
counts from the mask and the chosen small-modulus trial. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize
open SimplexTaperPacket (Word)
open OffsetCatalog (SiteAt Options)
open scoped Classical
noncomputable section

variable (gate : G)
include gate

theorem levels : Fast T input (fun q => vec (hs q).length (fun j => unary ((hs q).get j))) :=
  let z := Fast.const (side_read gate).1 []
  ((fastA gate).pair z).cat (((fastD gate).pair z).cat z)

theorem countRows : Fast T input (fun q => unary (Fintype.card (rows q.1))) :=
  (count gate).congr fun q =>
    congrArg unary (SimplexResidueRootRun.padded_card (SimplexSearch.large (ok q)) (b q)).symm

theorem countSites : Fast T input (fun q => unary (Fintype.card (SiteAt q.1))) := by
  apply (Size.words (side_read gate) ok).congr
  intro q
  simp only [SiteAt, Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

abbrev siteIndex := Σ q : Test, SiteAt q.1
abbrev siteInput (j : siteIndex) := pair (input j.1) (unary (Leaf.rank (ex j.1.1) j.2))

theorem readSite : Fast (fun j : siteIndex => T j.1) siteInput siteInput := by
  let π := fun j : siteIndex => j.1
  have n := (countSites gate).small.reindex π
  have s : Small (fun j : siteIndex => T j.1)
      (fun j => (unary (Leaf.rank (ex j.1.1) j.2)).length) :=
    n.mono fun j => by rw [unary_length]; exact ((ex j.1.1).symm j.2).isLt.le
  exact Fast.refl (((input_fast gate).1.reindex π).pair s)

theorem countOptions (g : OffsetCatalog.Compiled) :
    Fast (fun j : siteIndex => T j.1) siteInput (fun j => unary (Fintype.card (Options j.1.1 j.2))) :=
  g.count (y := fun j : siteIndex => j.1.1) (fun j => j.2)
    (readSite gate).fst.fst (readSite gate).snd

theorem readWord {ι : Type} {q : ι → Test} {x : ι → Bits}
    (w : ∀ j, SiteAt (q j).1)
    (env : Fast (T ∘ q) x (input ∘ q))
    (rank : Fast (T ∘ q) x (fun j => unary (Leaf.rank (ex (q j).1) (w j)))) :
    Fast (T ∘ q) x (fun j => Kernel.word (w j)) := by
  have hb := side_read gate
  have z := Kernel.atWord (env.trans ((Size.u hb ok).reindex q))
    ((Size.words hb ok).small.reindex q)
    (v := fun j => (Kernel.wordEquiv _).symm (w j)) rank
  exact z.congr fun j => by rw [Equiv.apply_symm_apply]

theorem words : Fast (fun j : siteIndex => T j.1) siteInput (fun j => Kernel.word j.2) :=
  readWord gate (q := fun j : siteIndex => j.1) (fun j => j.2) (readSite gate).fst (readSite gate).snd

end
end Sudoku.Frontier.Offset.Seed
