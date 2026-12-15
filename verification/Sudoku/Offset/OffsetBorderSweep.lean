import Sudoku.Offset.OffsetBorderStep

/-! The register used for one frontier need never hold a rejected set.
Its length bound follows from an injection into the final term family. -/
namespace Sudoku.Frontier.Offset.Border
open Rank
open scoped Classical

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {D : ι → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (e : ∀ i, Enum (D i)) (d : ∀ i, D i → ℕ) (H : ι → ℕ)
  (A : ι → Type) [∀ i, Fintype (A i)]
  (hn : Fast B x (fun i => unary (Fintype.card (D i))))
  (hh : Fast B x (fun i => unary (H i)))
  (hd : Fast (fun j : Σ i, Fin (Fintype.card (D i)) => B j.1)
    (fun j => Offset.pair (x j.1) (unary j.2.val))
    (fun j => unary (d j.1 (e j.1 j.2))))
  (hs : Small B (fun i => Fintype.card (Term (A i) (d i) (H i))))

include hn hh hs in
theorem stored_size (k : ι → ℕ) (hk : ∀ i, k i ≤ Fintype.card (D i)) :
    Small B (fun i => (sheet (record (e i) (d i)) (stage (e i) (d i) (H i) (k i))).length) := by
  apply sheet_small (hs.mono (fun i => sets_size (e i) (d i) (H i) (A i) (k i) (hk i)))
  let π := fun j : Σ i, Fin (stage (e i) (d i) (H i) (k i)).length => j.1
  unfold record
  apply Small.pair
  · apply (hh.small.reindex π).mono
    intro j
    rw [unary_length]
    exact ((stage_mem _ _ _ _ (hk j.1) _).mp (List.get_mem ..)).1.le
  · simp only [bitmap, List.length_ofFn]; exact hn.small.reindex π

set_option maxHeartbeats 800000 in
include hn hh hd hs in
theorem sweep :
    Fast B x (fun i => sheet (record (e i) (d i))
      (stage (e i) (d i) (H i) (Fintype.card (D i)))) := by
  let states i k := sheet (record (e i) (d i)) (stage (e i) (d i) (H i) k)
  apply Fast.iter states hn (empty_sheet e d H hn hh)
  let J := Σ i, Fin (Fintype.card (D i))
  let π : J → ι := Sigma.fst
  let b := B ∘ π
  let L (j : J) := stage (e j.1) (d j.1) (H j.1) j.2.val
  let arg (j : J) := Offset.pair (x j.1) (Offset.pair (unary j.2.val) (states j.1 j.2.val))
  have ss : Small b (fun j => (states j.1 j.2.val).length) :=
    stored_size (D := fun j : J => D j.1) (x := x ∘ π) (fun j => e j.1)
      (fun j => d j.1) (H ∘ π) (fun j => A j.1) (hn.reindex π) (hh.reindex π)
      (hs.reindex π) (fun j => j.2.val) (fun j => j.2.isLt.le)
  have sj : Small b (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex π).mono fun j => j.2.isLt.le
  have idg : Fast b arg arg := Fast.refl ((hn.1.reindex π).pair (sj.pair ss))
  have m : Fast b arg (fun j => sheet (record (e j.1) (d j.1)) (L j)) := idg.snd.snd
  have wt := (idg.fst.pair idg.snd.fst).trans hd
  have limit := idg.fst.trans (hh.reindex π)
  let p := fun q : Σ j : J, Fin (L j).length => q.1
  let t := fun q : Σ j : J, Fin (L j).length => (L q.1).get q.2
  have z := below (n := fun j => (L j).length) m.fst
  have grab : Fast (b ∘ p) (fun q => Offset.pair (arg q.1) (unary q.2.val))
      (fun q => record (e q.1.1) (d q.1.1) (t q)) :=
    sheet_get (A := fun q => Finset (D (π (p q)))) (l := fun q => L (p q))
      (e := fun q => record (e q.1.1) (d q.1.1)) (z.fst.trans (m.reindex p)) (j := fun q => q.2) z.snd
  have inp := Fast.refl ((idg.1.reindex p).pair grab.length)
  have hit (q : Σ j : J, Fin (L j).length) :
      e q.1.1 q.1.2 ∉ t q := by
    intro hh'
    have lt := ((stage_mem (e q.1.1) (d q.1.1) (H q.1.1) q.1.2.val q.1.2.isLt.le
      (t q)).mp (List.get_mem ..)).2 _ hh'
    simp at lt
  have u := encode_branch (D := fun q => D (π (p q))) (fun q => e q.1.1)
    (fun q => d q.1.1) (fun q => H q.1.1) t (fun q => q.1.2) hit inp.snd
    (inp.fst.trans (idg.snd.fst.reindex p)) (inp.fst.trans (wt.reindex p))
    (inp.fst.trans (limit.reindex p))
  exact (expand (A := fun j : J => Finset (D j.1)) (R := fun j : J => Finset (D j.1))
    (e := fun j => record (e j.1) (d j.1)) (l := L) m
    (fun j => record (e j.1) (d j.1)) (fun j => branch (d j.1) (H j.1) (e j.1 j.2)) u).congr
      (fun j => by unfold states; rw [advance _ _ _ _ j.2.isLt])
end Sudoku.Frontier.Offset.Border
