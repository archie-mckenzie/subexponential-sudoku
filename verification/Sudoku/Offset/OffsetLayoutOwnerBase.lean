import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetNatBits
import Sudoku.Offset.OffsetPreSparse

/-! The arithmetic index for the request (column, symbol) consists of
the four low digits of a candidate. Its two high digits specify the row. -/
namespace Sudoku.Frontier.Offset.Layout.Owner
open InputIndices Finset OffsetPre

variable {b : ℕ}

theorem band (r : Row b) : (coordEquiv b r).val / b = r.1.val := by
  rw [coordEquiv_val, Nat.add_mul_div_left _ _ r.2.pos, Nat.div_eq_of_lt r.2.isLt, Nat.zero_add]

theorem cellRow (c : Cell b) : (cellEquiv b c).val / b^2 = (coordEquiv b c.1).val := by
  rw [cellEquiv_val, Nat.add_mul_div_left _ _ (coordEquiv b c.2).pos,
      Nat.div_eq_of_lt (coordEquiv b c.2).isLt, Nat.zero_add]

theorem atTarget (r : Row b) (t : Cell b) :
    (candidateEquiv b ((r,t.1), t.2)).val =
      (cellEquiv b t).val + b^4*(coordEquiv b r).val := by
  simp only [candidateEquiv_val,cellEquiv_val]
  ring

theorem eligible (x : Bits) (hl : x.length = b^6) (r : Row b) (t : Cell b) :
    ((r,t.1),t.2) ∈ start b x ↔
    x[(cellEquiv b t).val + b^4*(coordEquiv b r).val]?.getD false = true := by
  let a : Candidate b := ((r,t.1),t.2)
  have h : (candidateEquiv b a).val < x.length := by rw [hl]; exact (candidateEquiv b a).isLt
  rw [start, mem_placements, FinMaskSelection.mem_decode, ← atTarget, List.getElem?_eq_getElem h,
    RecoveryProgramMask.mem_selected_at _ _ h]
  rfl

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}

theorem unpack (hn : Fast B x (fun i => unary (n i))) :
    Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => pair (x j.1) (unary j.2.val)) := by
  refine Fast.refl ((hn.1.reindex (fun j : Σ i, Fin (n i) => j.1)).pair ?_)
  simp only [unary_length]
  exact (hn.small.reindex (fun j : Σ i, Fin (n i) => j.1)).mono fun j => j.2.isLt.le

variable {b w U : ι → ℕ}

theorem rowSearch {t j : ι → ℕ} {a : ι → Bits}
    (hb : Fast B x (fun i => unary (b i)))
    (hw : Fast B x (fun i => unary (w i)))
    (ht : Fast B x (fun i => unary (t i)))
    (hj : Fast B x (fun i => unary (j i)))
    (ha : Fast B x a) :
    Fast B x (fun i => [decide (∃ r : Fin (b i ^ 2),
      ((a i)[t i + b i^4 * r.val]?.getD false && decide (r.val / b i % w i = j i)) = true)]) := by
  let f := fun i (r : Fin (b i ^ 2)) =>
    (a i)[t i + b i ^ 4 * r.val]?.getD false && decide (r.val / b i % w i = j i)
  apply Fast.anyFin f (hb.pow 2)
  let π := fun p : Σ i, Fin (b i^2) => p.1
  have h := unpack (hb.pow 2)
  have base := h.fst.trans (hb.reindex π)
  have low := h.fst.trans (ht.reindex π)
  have request := (h.fst.trans (ha.reindex π)).bit (low.add ((base.pow 4).mul h.snd))
  have label := (h.snd.div base).mod (h.fst.trans (hw.reindex π))
  exact request.boolAnd (label.natEq (h.fst.trans (hj.reindex π)))

theorem quota {j : ι → ℕ}
    (hb : Fast B x (fun i => unary (b i)))
    (hw : Fast B x (fun i => unary (w i)))
    (hj : Fast B x (fun i => unary (j i)))
    (hU : Fast B x (fun i => unary (U i))) :
    Fast B x (fun i => unary (U i -
      (univ.filter fun t : Fin (b i^4) => decide (t.val / b i^2 / b i % w i = j i) = true).card)) := by
  apply hU.sub
  let f := fun i (t : Fin (b i^4)) => decide (t.val / b i^2 / b i % w i = j i)
  apply Fast.countFin f (hb.pow 4)
  let π := fun p : Σ i, Fin (b i^4) => p.1
  have h := unpack (hb.pow 4)
  have base := h.fst.trans (hb.reindex π)
  exact (((h.snd.div (base.pow 2)).div base).mod (h.fst.trans (hw.reindex π))).natEq
    (h.fst.trans (hj.reindex π))

end Sudoku.Frontier.Offset.Layout.Owner
