import Sudoku.Offset.OffsetTowerDigitsDef
import Sudoku.Offset.OffsetTest

/-! Uniform loops over a table of mixed radices. A product is accumulated
only for positive radices. The comparison loop also handles a zero radix
by the usual natural division convention and uses no product register. -/
namespace Sudoku.Frontier.Offset.Tower

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {hs : ι → List ℕ} {n q j : ι → ℕ}

private theorem fold (s : ι → List ℕ → Bits)
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (hn : Fast B x (fun i => unary (n i))) (le : ∀ i, n i ≤ (hs i).length)
    (start : Fast B x (fun i => s i []))
    (sz : Small (fun k : Σ i, Fin (n i) => B k.1)
      (fun k => (s k.1 ((hs k.1).take k.2.val)).length))
    (next : ∀ {κ : Type} (f : κ → ι) (w : κ → Bits) (a : κ → List ℕ) (b : κ → ℕ),
      Fast (B ∘ f) w (fun k => s (f k) (a k)) →
      Fast (B ∘ f) w (fun k => unary (b k)) →
      Fast (B ∘ f) w (fun k => s (f k) (a k ++ [b k]))) :
    Fast B x (fun i => s i ((hs i).take (n i))) := by
  apply Fast.iter (fun i k => s i ((hs i).take k)) hn (by simpa using start)
  let I := Σ i, Fin (n i)
  let π : I → ι := Sigma.fst
  let a := fun (k : I) => (hs k.1).take k.2.val
  let w := fun (k : I) => pair (x k.1) (pair (unary k.2.val) (s k.1 (a k)))
  have u : Small (B ∘ π) (fun k => (unary k.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex π).mono fun k => k.2.isLt.le
  have inp : Fast (B ∘ π) w w := Fast.refl ((hn.1.reindex π).pair (u.pair sz))
  let idx : ∀ k : I, Fin (hs k.1).length :=
    fun k => ⟨k.2.val, k.2.isLt.trans_le (le k.1)⟩
  have rad := Fast.get (n := fun k : I => (hs k.1).length) (j := idx)
    (f := fun k t => unary ((hs k.1).get t))
    (inp.fst.trans (tab.reindex π)) inp.snd.fst
  apply (next π w a (fun k => (hs k.1).get (idx k)) inp.snd.snd rad).congr
  intro k
  rw [List.take_succ_eq_append_getElem (k.2.isLt.trans_le (le k.1))]
  rfl

theorem prod_take_le (a : List ℕ) (k : ℕ) (pos : ∀ h ∈ a, 0 < h) :
    (a.take k).prod ≤ a.prod := by
  have hp : 0 < (a.drop k).prod :=
    List.prod_pos_iff_forall_pos_nat.mpr fun _ h => pos _ (List.mem_of_mem_drop h)
  refine (Nat.le_mul_of_pos_right _ hp).trans_eq ?_
  rw [← List.prod_append, List.take_append_drop]

theorem prod_take_fast (len : Fast B x (fun i => unary (hs i).length))
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (pos : ∀ i h, h ∈ hs i → 0 < h) (sz : Small B (fun i => (hs i).prod))
    (hn : Fast B x (fun i => unary (n i))) (le : ∀ i, n i ≤ (hs i).length) :
    Fast B x (fun i => unary ((hs i).take (n i)).prod) := by
  apply fold (fun _ a => unary a.prod) tab hn le (Fast.const len.1 (unary 1))
  · simp only [unary_length]
    exact (sz.reindex (fun k : Σ i, Fin (n i) => k.1)).mono fun k =>
      prod_take_le _ _ (pos k.1)
  · intro κ f w a b ha hb
    apply (ha.mul hb).congr
    intro k
    simp

theorem prod_fast (len : Fast B x (fun i => unary (hs i).length))
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (pos : ∀ i h, h ∈ hs i → 0 < h) (sz : Small B (fun i => (hs i).prod)) :
    Fast B x (fun i => unary (hs i).prod) := by
  simpa only [List.take_length] using prod_take_fast len tab pos sz len (fun i => le_rfl)

theorem ok_append (a : List ℕ) (h q j : ℕ) :
    ok (a ++ [h]) q j =
      (ok a q j && decide (q / a.prod % h ≤ j / a.prod % h)) := by
  induction a generalizing q j with
  | nil => simp [ok]
  | cons b a ih =>
    simp [ok, ih, Nat.div_div_eq_div_mul, Bool.and_assoc]
    rfl

private def state (q j : ℕ) (a : List ℕ) :=
  pair (unary (q / a.prod)) (pair (unary (j / a.prod)) [ok a q j])

theorem ok_fast (len : Fast B x (fun i => unary (hs i).length))
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (hq : Fast B x (fun i => unary (q i))) (hj : Fast B x (fun i => unary (j i))) :
    Fast B x (fun i => [ok (hs i) (q i) (j i)]) := by
  suffices h : Fast B x (fun i => state (q i) (j i) ((hs i).take (hs i).length)) by
    simpa only [List.take_length] using h.snd.snd
  apply fold (fun i => state (q i) (j i)) tab len (fun _ => le_rfl)
  · simpa [state,ok] using hq.pair (hj.pair (Fast.const len.1 [true]))
  · let I := Σ i, Fin (hs i).length
    let π : I → ι := Sigma.fst
    let a := fun k : I => (hs k.1).take k.2.val
    have sq : Small (B ∘ π) (fun k => (unary (q k.1 / (a k).prod)).length) := by
      simp only [unary_length]
      exact (hq.small.reindex π).mono fun k => Nat.div_le_self _ _
    have sj : Small (B ∘ π) (fun k => (unary (j k.1 / (a k).prod)).length) := by
      simp only [unary_length]
      exact (hj.small.reindex π).mono fun k => Nat.div_le_self _ _
    exact sq.pair (sj.pair (y := fun k => [ok (a k) (q k.1) (j k.1)])
      (.const _ 1))
  · intro κ f w a h ha hh
    have u := ha.fst
    have v := ha.snd.fst
    have good := ha.snd.snd.and ((u.mod hh).le (v.mod hh))
    apply ((u.div hh).pair ((v.div hh).pair good)).congr
    intro k
    simp [state,ok_append,Nat.div_div_eq_div_mul]

end Sudoku.Frontier.Offset.Tower
