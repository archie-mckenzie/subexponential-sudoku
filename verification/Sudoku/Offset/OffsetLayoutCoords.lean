import Sudoku.Offset.OffsetLayoutData

/-! Recover the shell coordinates of every bin from its arithmetic
number. Only a forward enumeration of the shell is needed. -/
namespace Sudoku.Frontier.Offset.Layout
open SimplexOffsetBits SimplexTaperShellPoly
noncomputable section
variable {ι : Type} {T n u K h S J : ι → ℕ} {x : ι → Bits}
  (dom : Kernel.Domain T x (fun i => Word (u i) × Key (h i) (S i) (J i)))
  (card : ∀ i, Fintype.card (Word (u i) × Key (h i) (S i) (J i)) = K i)

def groupEquiv (i : ι) : Fin (K i) ≃ Word (u i) × Key (h i) (S i) (J i) :=
  (finCongr (card i).symm).trans (dom.enum i)

theorem coordinates
    (rep : ∀ i w, dom.rep i w = Kernel.slot w)
    (f : ∀ i, Fin (n i) → Word (u i) × Key (h i) (S i) (J i))
    (tags : ∀ i, Fin (n i) → Bits)
    (hn : Fast T x (fun i => unary (n i)))
    (he : Fast T x (fun i => vec (n i) (fun j =>
      pair (unary ((groupEquiv dom card i).symm (f i j)).val) (tags i j)))) :
    Fast T x (fun i => vec (n i) (fun j => Kernel.slot (f i j))) ∧
    Fast T x (fun i => vec (n i) (fun j => Kernel.word (f i j).1)) := by
  let I := Σ i, Fin (n i)
  let π := fun j : I => j.1
  have q := row hn
  have atj := (q.fst.trans (he.reindex π)).get (j := fun j : I => j.2) q.snd
  let v := fun j : I => (dom.enum j.1).symm (f j.1 j.2)
  have a := (q.fst.pair atj.fst).trans (dom.atIdx.reindex (fun j : I => ⟨j.1,v j⟩))
  have b : Fast (fun j : I => T j.1) (fun j => pair (x j.1) (unary j.2.val))
      (fun j => Kernel.slot (f j.1 j.2)) := by
    exact a.congr (fun j => by simp [v,rep])
  exact ⟨Fast.vec _ hn b,Fast.vec _ hn b.fst⟩
end
end Sudoku.Frontier.Offset.Layout
