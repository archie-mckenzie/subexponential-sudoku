import Sudoku.Offset.OffsetSeedOrder
import Sudoku.Offset.OffsetJobView

/-! Decode arithmetic packet and tag positions into their components.
The order of the components agrees with the root enumeration. -/
namespace Sudoku.Frontier.Offset.Seed
open Kernel
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}
  {P F : ι → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (F i)]

def finPort (hn : Fast B x (fun i => unary (n i))) :
    Domain B x (fun i => Fin (n i)) where
  rep _ j := unary j.val
  inj _ _ _ e := Fin.ext (by simpa using congrArg List.length e)
  enum i := finOrder (n i)
  card := hn.congr (fun i => by simp)
  atIdx := by
    have h : Fast B x (fun i => unary (Fintype.card (Fin (n i)))) :=
      hn.congr fun i => by simp
    exact (arg h).snd

theorem portInjective {A : Type} [Fintype A] (e : Runner.Enum A) :
    Function.Injective (Runner.pos e) := by
  intro a b eq
  exact e.symm.injective (Fin.ext (by simpa [Runner.pos,Leaf.rank] using congrArg List.length eq))

theorem portRead (p : Domain B x P) :
    Fast (fun j : Σ i, P i => B j.1)
      (fun j => pair (x j.1) (Runner.pos (p.enum j.1) j.2))
      (fun j => p.rep j.1 j.2) := by
  let a := fun j : Σ i, P i => (⟨j.1,(p.enum j.1).symm j.2⟩ : Σ i, Fin (Fintype.card (P i)))
  apply (p.atIdx.reindex a).congr
  intro j
  simp only [Function.comp_apply,a,Equiv.apply_symm_apply]

theorem jointRead (p : Domain B x P) (f : Domain B x F) :
    Fast (fun j : Σ i, P i × F i => B j.1)
      (fun j => pair (x j.1) (pair (Runner.pos (p.enum j.1) j.2.1) (Runner.pos (f.enum j.1) j.2.2)))
      (fun j => pair (p.rep j.1 j.2.1) (f.rep j.1 j.2.2)) := by
  let I := Σ i, P i × F i
  let π := fun j : I => j.1
  let a := fun j : I => (⟨j.1,j.2.1⟩ : Σ i, P i)
  let b := fun j : I => (⟨j.1,j.2.2⟩ : Σ i, F i)
  have sp : Small (B ∘ π) (fun j => (Runner.pos (p.enum j.1) j.2.1).length) := by
    simp only [Runner.pos,unary_length]
    exact (p.card.small.reindex π).mono fun j => ((p.enum j.1).symm j.2.1).isLt.le
  have sf : Small (B ∘ π) (fun j => (Runner.pos (f.enum j.1) j.2.2).length) := by
    simp only [Runner.pos,unary_length]
    exact (f.card.small.reindex π).mono fun j => ((f.enum j.1).symm j.2.2).isLt.le
  have y := Fast.refl ((p.card.1.reindex π).pair (sp.pair sf))
  exact ((y.fst.pair y.snd.fst).trans ((portRead p).reindex a)).pair
    ((y.fst.pair y.snd.snd).trans ((portRead f).reindex b))

end
end Sudoku.Frontier.Offset.Seed
