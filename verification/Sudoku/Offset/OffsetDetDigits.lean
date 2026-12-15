import Sudoku.Offset.OffsetTowerDigits

/-! Fixed-code enumeration of a rectangular family of choices.
The digit of an address is computed by dividing by the product of
preceding radices. The inverse of the indexing equivalence is only used
to prove coverage, never by the lookup routine. -/
namespace Sudoku.Frontier.Offset.Leaf

section Digits
variable {n : ℕ} (m : Fin n → ℕ)

private def readDigit (a : Fin (∏ j, m j)) (j : Fin n) : Fin (m j) :=
  ⟨a.val / ((List.ofFn m).take j.val).prod % m j, Nat.mod_lt _ (by
    by_contra! e
    have h : ∏ k, m k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (Nat.eq_zero_of_le_zero e)
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)) h)⟩

private theorem readDigit_injective : Function.Injective (readDigit m) := by
  intro a b e
  have aux (k : ℕ) (hk : k ≤ n) :
      a.val % ((List.ofFn m).take k).prod = b.val % ((List.ofFn m).take k).prod := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have t : k < (List.ofFn m).length := by simpa using hk
      rw [List.take_succ_eq_append_getElem t, List.prod_append, List.prod_singleton,
        Nat.mod_mul, Nat.mod_mul, ih (by omega)]
      have h := congrArg Fin.val (congrFun e ⟨k, hk⟩)
      simp only [List.getElem_ofFn]
      exact congrArg (fun q => b.val % ((List.ofFn m).take k).prod +
        ((List.ofFn m).take k).prod * q) h
  apply Fin.ext
  have h := aux n le_rfl
  rw [List.take_of_length_le (by simp : (List.ofFn m).length ≤ n), List.prod_ofFn,
    Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact h

noncomputable def decode : Fin (∏ j, m j) ≃ (∀ j, Fin (m j)) :=
  Equiv.ofBijective (readDigit m) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨readDigit_injective m, by simp [Fintype.card_pi]⟩)

theorem decode_val (a : Fin (∏ j, m j)) (j : Fin n) :
    (decode m a j).val = a.val / ((List.ofFn m).take j.val).prod % m j := rfl

private theorem table :
    vec (List.ofFn m).length (fun j => unary ((List.ofFn m).get j)) =
      vec n (fun j => unary (m j)) := by
  have h {k : ℕ} (f : Fin k → ℕ) :
      vec k (fun j => unary (f j)) = (List.ofFn f).flatMap (fun a => pair (unary a) []) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
    rfl
  rw [h, h, List.ofFn_get]

end Digits

section Programs
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}
    (m : ∀ i, Fin (n i) → ℕ)
    (pos : ∀ i j, 0 < m i j)
    (hs : Small B (fun i => ∏ j, m i j))
    (hn : Fast B x (fun i => unary (n i)))
    (hm : Fast B x (fun i => vec (n i) (fun j => unary (m i j))))

include pos hs hn hm in
private theorem partialProduct {k : ι → ℕ} (hk : Fast B x (fun i => unary (k i)))
    (le : ∀ i, k i ≤ n i) :
    Fast B x (fun i => unary ((List.ofFn (m i)).take (k i)).prod) := by
  refine Tower.prod_take_fast (hs := fun i => List.ofFn (m i)) ?_ ?_ ?_ ?_ hk ?_
  · simpa only [List.length_ofFn] using hn
  · exact hm.congr (fun i => (table (m i)).symm)
  · intro i h e
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp e
    exact pos i j
  · simpa only [List.prod_ofFn] using hs
  · simpa only [List.length_ofFn] using le

include pos hs hn hm in
theorem product : Fast B x (fun i => unary (∏ j, m i j)) := by
  apply (partialProduct m pos hs hn hm hn (fun _ => le_rfl)).congr
  intro i
  rw [List.take_of_length_le (by simp : (List.ofFn (m i)).length ≤ n i), List.prod_ofFn]

include pos hs hn hm in
theorem digits {a : ∀ i, Fin (∏ j, m i j)} (ha : Fast B x (fun i => unary (a i).val)) :
    Fast B x (fun i => vec (n i) (fun j => unary (decode (m i) (a i) j).val)) := by
  apply Fast.vec _ hn
  let I := Σ i, Fin (n i)
  let p : I → ι := Sigma.fst
  let y : I → Bits := fun j => pair (x j.1) (unary j.2.val)
  have l : Small (B ∘ p) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex p).mono fun j => j.2.isLt.le
  have g : Fast (B ∘ p) y y := Fast.refl ((hn.1.reindex p).pair l)
  have htab := g.fst.trans (hm.reindex p)
  have hrad := Fast.get (n := n ∘ p) (f := fun j k => unary (m (p j) k))
    (j := fun j => j.2) htab g.snd
  have hprod := partialProduct (n := n ∘ p) (fun j => m (p j)) (fun j => pos (p j))
    (hs.reindex p) (g.fst.trans (hn.reindex p)) htab
    (k := fun j => j.2.val) g.snd (fun j => j.2.isLt.le)
  exact ((g.fst.trans (ha.reindex p)).div hprod).mod hrad

end Programs
end Sudoku.Frontier.Offset.Leaf
