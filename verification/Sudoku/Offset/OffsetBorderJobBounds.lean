import Sudoku.Offset.OffsetViewPull
import Sudoku.Offset.OffsetBorderWeight
import Sudoku.Offset.OffsetViewDirs
import Sudoku.Offset.OffsetJobStepEnum
import Sudoku.Offset.OffsetBorderSheet

/-! The two term lists of a nonterminal call are separately bounded by
the same global envelope. The ranks needed by the cost program refer to
the exact same ordering as the order of the corresponding directions. -/
namespace Sudoku.Frontier.Offset.Runner.View
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
  {a : ∀ i, Job (s i + 1) (v i + 1)} (h : View a x)

private theorem transferCard {Z : Type} {u v : Fintype Z} {n : ℕ}
    (h : @Fintype.card Z u ≤ n) : @Fintype.card Z v ≤ n := by
  rwa [show v = u from Subsingleton.elim _ _]

theorem term_limits {s v : ℕ} (a : Job (s+1) (v+1)) :
    Fintype.card a.leftTerm ≤ Size.T a.p.b ∧ Fintype.card a.rightTerm ≤ Size.T a.p.b := by
  have w := Border.term_card_le (C := 64) (k := a.p.k) (N := a.p.n) (s := s) (v := v)
    a.A a.D a.p.bits a.freq a.lev.order_pos
    (Border.generic_charge (C:=64) (k:=a.p.k) (N:=a.p.n) (s:=s) (v:=v) a.A a.D a.p.bits a.freq
      a.lev.toLarge.kpos a.lev.hpos a.lev.he a.lev.hl a.lev.hv)
  have h := a.affordable.trans (Size.query_le a.p.b)
  exact ⟨transferCard (Z := a.leftTerm) (w.1.trans h),
    transferCard (Z := a.rightTerm) (w.2.trans h)⟩

theorem term_small (a : ∀ i, Job (s i + 1) (v i + 1)) :
    Small (fee a) (fun i => Fintype.card (a i).leftTerm) ∧
    Small (fee a) (fun i => Fintype.card (a i).rightTerm) :=
  ⟨(Small.base _).mono (fun i => (term_limits (a i)).1),
    (Small.base _).mono (fun i => (term_limits (a i)).2)⟩

include h in
theorem dirWeights :
    Fast (fun j : Σ i, Fin (Fintype.card (a i).Dir) => fee a j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => unary ((a j.1).freq ((a j.1).dirs j.2))) := by
  let π := fun j : Σ i, Fin (Fintype.card (a i).Dir) => j.1
  have y := Border.below h.dirs.card
  exact (h.pull π y.fst).dirCost (z := fun j => j.2) y.snd

end
end Sudoku.Frontier.Offset.Runner.View
