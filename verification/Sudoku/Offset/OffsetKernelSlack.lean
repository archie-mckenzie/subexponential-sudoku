import Sudoku.Offset.OffsetKernelInput

/-! The two boundary tests only need the slack coordinate of a monomial.
It can be computed by concatenating the unary coordinates of the key. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexTaperShellPoly SimplexCall
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {u h S J R : ι → ℕ}

private theorem pulse (n : ℕ) (f : Fin n → ℕ) :
    (List.finRange n).flatMap (fun j => unary (f j)) = unary (∑ j, f j) := by
  induction n with
  | zero => simp [unary]
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,Fin.sum_univ_succ]
    change unary (f 0) ++ (List.finRange n).flatMap
      (fun j => unary (f j.succ)) = _
    rw [ih (fun j => f j.succ)]
    simp [unary]

theorem slack {a : ∀ i, Slots u h S J i} (s : Shape B x u h S J R)
    (ha : Fast B x (fun i => slot (a i))) :
    Num B x (fun i => SimplexTaperSize.weight (a i).2.val none) := by
  let π := fun j : Σ i, Fin (h i) => j.1
  have e := (ctx s.hh).trans (ha.snd.reindex π)
  have get := e.get (j := fun j => j.2) (n := h ∘ π) (ctxIdx s.hh)
  have t : Num B x (fun i => ∑ j, powers (a i).2 j) :=
    (Fast.tabFin (fun i j => unary (powers (a i).2 j)) s.hh get).congr
      (fun i => pulse (h i) (powers (a i).2))
  apply (s.hS.sub t).congr
  intro i
  have hh := power_total (a i).2
  exact congrArg unary (Nat.sub_eq_of_eq_add hh.symm)

theorem Shape.encode {a : ∀ i, Slots u h S J i} (s : Shape B x u h S J R)
    (ha : Fast B x (fun i => slot (a i))) :
    Fast B x (fun i => s.dom.rep i (a i)) :=
  ha.congr (fun i => by rw [s.enc])

end
end Sudoku.Frontier.Offset.Kernel
