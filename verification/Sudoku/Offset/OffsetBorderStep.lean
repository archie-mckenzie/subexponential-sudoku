import Sudoku.Offset.OffsetBorderSubsets
import Sudoku.Offset.OffsetBorderSheet
import Sudoku.Offset.OffsetRank
import Sudoku.Offset.OffsetNatBits
import Sudoku.Offset.OffsetTest

/-! Encoding a subset by its total weight and its membership word lets
one direction be considered by a single scan of the surviving prefix. -/
namespace Sudoku.Frontier.Offset.Border
open Finset Rank
open scoped Classical

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {D : ι → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (e : ∀ i, Enum (D i)) (d : ∀ i, D i → ℕ) (H : ι → ℕ)

def bitmap {D : Type} [Fintype D] [DecidableEq D] (e : Enum D) (t : Finset D) :=
  List.ofFn (selected t ∘ e)

def record {D : Type} [Fintype D] [DecidableEq D] (e : Enum D) (d : D → ℕ) (t : Finset D) :=
  Offset.pair (unary (∑ i ∈ t, d i)) (bitmap e t)

theorem fast_empty
    (hn : Fast B x (fun i => unary (Fintype.card (D i)))) :
    Fast B x (fun i => bitmap (e i) ∅) := by
  refine (Fast.tabFin (n := fun i => Fintype.card (D i)) (fun _ _ => [false]) hn
    (Fast.const (below hn).1 [false])).congr ?_
  intro i
  rw [bitmap,List.ofFn_eq_map,← List.map_eq_flatMap]
  simp [selected,Function.comp_def]

theorem fast_insert (t : ∀ i, Finset (D i)) (j : ∀ i, Fin (Fintype.card (D i)))
    (hm : Fast B x (fun i => bitmap (e i) (t i)))
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => bitmap (e i) (insert (e i (j i)) (t i))) := by
  have hn : Fast B x (fun i => unary (Fintype.card (D i))) :=
    hm.size.congr fun i => by simp [bitmap,unary]
  let π := fun k : Σ i, Fin (Fintype.card (D i)) => k.1
  have a := below hn
  have b := (a.fst.trans (hm.reindex π)).bit a.snd
  have c := a.snd.natEq (a.fst.trans (hj.reindex π))
  refine (Fast.tabFin (fun i k => [selected (insert (e i (j i)) (t i)) (e i k)]) hn
    ((c.or b).congr ?_)).congr ?_
  · intro k
    have hk : k.2.val < (bitmap (e k.1) (t k.1)).length := by simp [bitmap]
    simp only [Function.comp_apply, π, List.getElem?_eq_getElem hk, Option.getD_some]
    simp [bitmap,selected,Function.comp_def, Fin.val_inj]
  · intro i
    rw [bitmap,List.ofFn_eq_map,← List.map_eq_flatMap]
    rfl

theorem encode_branch (t : ∀ i, Finset (D i)) (j : ∀ i, Fin (Fintype.card (D i)))
    (hs : ∀ i, e i (j i) ∉ t i)
    (hm : Fast B x (fun i => record (e i) (d i) (t i)))
    (hj : Fast B x (fun i => unary (j i).val))
    (hc : Fast B x (fun i => unary (d i (e i (j i)))))
    (hh : Fast B x (fun i => unary (H i))) :
    Fast B x (fun i => sheet (record (e i) (d i)) (branch (d i) (H i) (e i (j i)) (t i))) := by
  have a := hm.fst.add hc
  have b := fast_insert e t j hm.snd hj
  have c := (a.pair b).congr (z := fun i => record (e i) (d i) (insert (e i (j i)) (t i)))
    (fun i => by rw [record,sum_insert (hs i),Nat.add_comm])
  have w := hm.pair (Fast.const hm.1 [])
  have u := c.pair (Fast.const hm.1 [])
  apply ((a.lt hh).cond ((Fast.const hm.1 (unary 2)).pair (w.cat u))
    ((Fast.const hm.1 (unary 1)).pair w)).congr
  intro i
  simp only [branch,decide_eq_true_eq]
  split <;> simp only [sheet, rows, List.flatMap_cons, List.flatMap_nil, List.append_nil] <;> rfl

theorem empty_sheet
    (hn : Fast B x (fun i => unary (Fintype.card (D i))))
    (hh : Fast B x (fun i => unary (H i))) :
    Fast B x (fun i => sheet (record (e i) (d i)) (stage (e i) (d i) (H i) 0)) := by
  have w := ((Fast.const hn.1 (unary 0)).pair (fast_empty e hn)).pair (Fast.const hn.1 [])
  have g := (Fast.const hn.1 (unary 0)).lt hh
  apply (g.cond ((Fast.const hn.1 (unary 1)).pair w)
    (Fast.const hn.1 (Offset.pair (unary 0) []))).congr
  intro i
  simp only [stage, decide_eq_true_eq]
  split <;> simp [sheet,rows,record]

end Sudoku.Frontier.Offset.Border
