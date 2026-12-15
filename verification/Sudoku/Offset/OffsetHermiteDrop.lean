import Sudoku.Offset.OffsetKernelInput
import Sudoku.Offset.OffsetJetBase
import Sudoku.Offset.SimplexCallCut

/-! Deleting the selected bit restricts exactly the three arrays that carry
word coordinates. A surviving position is read from its original index. -/
namespace Sudoku.Frontier.Offset
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {v : ι → ℕ}

theorem Fast.eraseVec {k : ∀ i, Fin (v i + 1)} {g : ∀ i, Fin (v i + 1) → Bits}
    (m : Fast B x (fun i => Offset.vec (v i + 1) (g i)))
    (hv : Fast B x (fun i => unary (v i)))
    (hk : Fast B x (fun i => unary (k i).val)) :
    Fast B x (fun i => Offset.vec (v i) (fun j => g i ((k i).succAbove j))) := by
  apply Fast.vec _ hv
  let J := Σ i, Fin (v i)
  let f : J → ι := Sigma.fst
  have u := Scalar.extendFin hv
  have c := u.snd.lt (u.fst.trans (hk.reindex f))
  have p := u.snd.add (Fast.const u.1 (unary 1))
  have idx := (c.cond u.snd p).congr
    (z := fun j : J => unary ((k j.1).succAbove j.2).val) (fun j => by
      simp only [decide_eq_true_eq]
      split
      next h => rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
      next h => rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]; rfl)
  exact Fast.get (n := fun j : J => v j.1 + 1)
    (f := fun j => g j.1) (j := fun j => (k j.1).succAbove j.2)
    (u.fst.trans (m.reindex f)) idx

namespace Kernel
variable {P F K : ι → Type} [∀ i, CommRing (K i)] {h : ι → ℕ}
  {r : Scalar B x K} {p : Port P} {f : Port F}
  {d : Datum K P F (fun i => v i + 1) h}

theorem Inputs.drop {k : ∀ i, Fin (v i + 1)} (m : Inputs r p f d)
    (hv : Num B x v) (hk : Idx B x k) :
    Inputs r p f (fun i => (d i).drop (k i)) where
  pinj := m.pinj
  finj := m.finj
  g := Fast.eraseVec (k := k) (g := fun i j => unary ((d i).g j).val) m.g hv hk
  a := Fast.eraseVec (k := k) (g := fun i j => r.rep i ((d i).a j)) m.a hv hk
  U := m.U
  v := by
    let J := Σ i, P i
    let π : J → ι := Sigma.fst
    have u := Fast.refl m.v.1
    exact Fast.eraseVec (v := v ∘ π) (k := fun j => k j.1)
      (g := fun j l => r.rep j.1 ((d j.1).v j.2 l)) m.v
      (u.fst.trans (hv.reindex π)) (u.fst.trans (hk.reindex π))
  w := m.w

end Kernel
end Sudoku.Frontier.Offset
