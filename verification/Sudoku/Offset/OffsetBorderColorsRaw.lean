import Sudoku.Offset.OffsetBorderColorsRank
import Sudoku.Offset.SimplexRatePairs

/-! Bit-by-bit rank decoding of one auxiliary word and a balance test on
the two decoded words. All powers scanned are bounded by the number of
balanced pairs. -/
namespace Sudoku.Frontier.Offset.BorderColors
open SimplexColorPair SimplexBlockSplit SimplexRatePairs Fintype
open scoped Classical
noncomputable section

theorem bit_val {A : Type} [Fintype A] (e : Fin (card A) ≃ A)
    (k : Fin (2^card A)) (j : Fin (card A)) :
    one e k (e j) = decide (k.val / 2^j.val % 2 = 1) := by
  change finTwoEquiv (finFunctionFinEquiv.symm k (e.symm (e j))) = _
  rw [e.symm_apply_apply]
  have hv (g : Fin 2) : finTwoEquiv g = decide (g.val = 1) := by fin_cases g <;> decide
  rw [hv]
  rfl

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}

private theorem inside {n : ι → ℕ} (h : Fast B x (fun i => unary (n i))) :
    let w := fun j : Σ i, Fin (n i) => pair (x j.1) (unary j.2.val)
    Fast (fun j => B j.1) w w := by
  let π := fun j : Σ i, Fin (n i) => j.1
  exact Fast.refl ((h.1.reindex π).pair
    ((h.small.reindex π).mono (fun j => (unary_length _).le.trans j.2.isLt.le)))

variable {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (e : ∀ i, Fin (card (A i)) ≃ A i)
    (h : Fast B x (fun i => unary (card (A i))))
    (s : Small B (fun i => card (Pair (A i))))

include e h s

theorem power : Fast B x (fun i => unary (2^card (A i))) :=
  (Fast.const h.1 (unary 2)).powVar h (s.mono fun i => power_le (e i))

theorem boundFast : Fast B x (fun i => unary (bound (card (A i)))) :=
  (power e h s).mul (power e h s)

variable {k : ∀ i, Fin (2^card (A i))} (hk : Fast B x (fun i => unary (k i).val))

include hk in
theorem bits :
    Fast (fun j : Σ i, Fin (card (A i)) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => [one (e j.1) (k j.1) (e j.1 j.2)]) := by
  let π := fun j : Σ i, Fin (card (A i)) => j.1
  have g := inside h
  have t := Fast.const g.1 (unary 2)
  have hp := t.powVar g.snd ((s.reindex π).mono fun j =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) j.2.isLt.le).trans (power_le (e j.1)))
  have r := g.fst.trans (hk.reindex π)
  exact (((r.div hp).mod t).natEq (Fast.const g.1 (unary 1))).congr
    fun j => by rw [bit_val]

include hk in
theorem word :
    Fast B x (fun i => List.ofFn (fun j => one (e i) (k i) (e i j))) := by
  refine (Fast.tabFin (fun i j => [one (e i) (k i) (e i j)]) h (bits e h s hk)).congr fun i => ?_
  rw [List.ofFn_eq_map, List.map_eq_flatMap]

include hk in
theorem massFast :
    Fast B x (fun i => unary (mass (one (e i) (k i))).val) := by
  let f := fun i j => !(one (e i) (k i) (e i j))
  refine (Fast.countFin f h (bits e h s hk).not).congr fun i => ?_
  let q := fun j => f i j = true
  let t : {j // q j} ≃ Fiber (one (e i) (k i)) false :=
    (e i).subtypeEquiv (fun _ => by simp [q,f])
  change unary (Finset.univ.filter q).card =
    unary (card (Fiber (one (e i) (k i)) false))
  rw [← card_congr t, card_subtype]

omit hk
theorem goodFast {p : ∀ i, Fin (bound (card (A i)))} (hp : Fast B x (fun i => unary (p i).val)) :
    Fast B x (fun i => [good (e i) (p i)]) := by
  have ht := power e h s
  let z := fun i => finProdFinEquiv.symm (p i)
  have hr := massFast e h s (k := fun i => (z i).1) (hp.div ht)
  have hc := massFast e h s (k := fun i => (z i).2) (hp.mod ht)
  refine (hr.natEq hc).congr fun i => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [good,decide_eq_true_eq,decide_eq_true_eq,iff_mass,← Fin.val_inj]
  rfl

end
end Sudoku.Frontier.Offset.BorderColors
