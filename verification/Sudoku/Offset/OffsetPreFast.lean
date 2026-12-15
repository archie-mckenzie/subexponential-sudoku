import Sudoku.Offset.OffsetPreThin

/-! Compiled reduction to bounded-degree masks. The number of guesses
is a fourth power of the sparse branch budget. All calls made to the
inner program satisfy its degree promise, even for invalid guesses. -/
namespace Sudoku.Frontier.OffsetPre

open Offset SimplexSweep OffsetBackend NativeSudokuDecision
variable {ι : Type} {B b t : ι → ℕ} {x w : ι → Bits}

theorem fast_scale (hb : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => unary (Nat.log 2 (size (b i)+16)+1)) := by
  have n := (Fast.const hb.1 (unary 4)).mul (hb.pow 4)
  have l := (n.add (.const hb.1 (unary 16))).log2
  exact (l.add (.const hb.1 (unary 1))).congr fun i => by rw [Nat.log2_eq_log_two]; rfl

theorem fast_width (hb : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => unary (width (b i))) := by
  have four := Fast.const hb.1 (unary 4)
  have fuel := ((four.mul (hb.pow 4)).div ((fast_scale hb).pow 2)).add (.const hb.1 (unary 1))
  exact four.mul fuel

theorem fast_split (hb : Fast B x (fun i => unary (b i))) (hw : Fast B x w)
    (hl : ∀ i, (w i).length = b i ^ 6)
    (ht : Fast B x (fun i => unary (t i))) (hs : Small B (fun i => choices (b i))) :
    Fast B x (fun i => emit (splitMask (b i) (w i) (t i))) := by
  have hk := (fast_scale hb).pow 8
  have ha : Fast B x (fun i => emit (start (b i) (w i))) :=
    hw.congr fun i => (emit_start (hl i)).symm
  have hp := fast_picks hb (fast_width hb) ht hs
  exact fast_second hb hk (fast_first hb hk ha hp)

variable {good : ℕ → Prop} {T : ℕ → ℕ}

theorem fast_side (ht : ∀ b, b ≤ T b) :
    Fast (fun i : Record good => T i.val.1) (fun i => i.val.2)
      (fun i => unary i.val.1) := by
  have h : Small (fun i : Record good => T i.val.1) (fun i => i.val.2.length) :=
    ((Small.base _).pow 6).mono fun i => i.property.2.1.le.trans (Nat.pow_le_pow_left (ht _) 6)
  have raw : Fast (fun i : Record good => T i.val.1) (fun i => i.val.2)
      (fun i => unary i.val.2.length) := (Fast.refl h).size
  exact (raw.nthRoot 6 (by decide)).congr fun i => by
    rw [i.property.2.1,Nat.nthRoot_pow (by decide : (6:ℕ) ≠ 0)]

def sparseAt (r : Record good) (v : Fin (choices r.val.1)) : Sparse good :=
  ⟨(r.val.1,emit (splitMask r.val.1 r.val.2 v.val)),r.property.1,emit_length _,by
    intro u
    dsimp only
    rw [start_emit]
    exact thin_degree ..⟩

set_option maxHeartbeats 550000 in
theorem branches (hs : ∀ b, good b → scheduled b)
    (hb : ∀ b, b ≤ T b) (ht : ∀ b, treeCap b ≤ T b)
    (leaf : Fast (fun r : Sparse good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2])) :
    Fast (fun r : Record good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2]) := by
  let b (r : Record good) := r.val.1
  let φ := fun j : Σ r : Record good, Fin (choices (b r)) => sparseAt j.1 j.2
  let π := fun j : Σ r : Record good, Fin (choices (b r)) => j.1
  let f (r : Record good) (v : Fin (choices (b r))) := answer (b r) (sparseAt r v).val.2
  have h := fast_side (good := good) hb
  have s : Small (T ∘ b) (fun i => choices (b i)) := by
    apply ((Small.base _).pow 4).mono
    intro i
    rw [choices_eq (hs (b i) i.property.1)]
    exact Nat.pow_le_pow_left (ht _) _
  have count := ((h.pow 6).add (.const h.1 (unary 1))).powVar (fast_width h) s
  have env := indexed_input count
  have H := env.fst.trans (h.reindex π)
  have split := fast_split H env.fst (fun j => j.1.property.2.1) env.snd (s.reindex π)
  have each := split.trans (leaf.reindex φ)
  apply (Fast.anyFin f count each).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (choices_iff (hs _ i.property.1) i.property.2.2).symm

end Sudoku.Frontier.OffsetPre
