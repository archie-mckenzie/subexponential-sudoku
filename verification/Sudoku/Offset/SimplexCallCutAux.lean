import Sudoku.Offset.SimplexCall
import Sudoku.Offset.SimplexTaperPacketCut

/-! Each restricted active pool is in bijection with the shorter words. -/
namespace Sudoku.Frontier.SimplexCall
open Finset SimplexTaperPacket
open scoped Classical
noncomputable section

variable {W : Pool} {I P F : Type} {u h S J : ℕ}

theorem Route.dropBij (r : Route W I P F (u+1) h S J) (i : Fin (u+1)) (b : Bool) :
    Function.Bijective (fun x : ↥(part r.active (fun z => r.word z i) b) =>
      r.word x.val ∘ i.succAbove) := by
  have back (x : ↥(part r.active (fun z => r.word z i) b)) :
      i.insertNth (α := fun _ => Bool) b (r.word x.val ∘ i.succAbove) = r.word x.val :=
    Fin.insertNth_eq_iff.mpr ⟨(mem_filter.mp x.2).2.symm, rfl⟩
  constructor
  · intro x y eq
    have hxy : r.word x.val = r.word y.val := by
      rw [← back x, ← back y, show r.word x.val ∘ i.succAbove = r.word y.val ∘ i.succAbove from eq]
    have e := r.bij.1 (a₁ := ⟨x.val,(mem_filter.mp x.2).1⟩)
      (a₂ := ⟨y.val,(mem_filter.mp y.2).1⟩) hxy
    exact Subtype.ext (congrArg (fun t : ↥r.active => t.val) e)
  · intro z
    obtain ⟨x,hx⟩ := r.bij.2 (i.insertNth (α := fun _ => Bool) b z)
    change r.word x.val = _ at hx
    have mem : x.val ∈ part r.active (fun t => r.word t i) b := by
      exact mem_filter.mpr ⟨x.2, (Fin.eq_insertNth_iff.mp hx).1⟩
    exact ⟨⟨x.val,mem⟩,(Fin.eq_insertNth_iff.mp hx).2⟩

end
end Sudoku.Frontier.SimplexCall
