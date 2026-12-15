import Sudoku.Offset.OffsetFast

/-! Tests on a singleton Boolean consult only the selected branch. The
two branch programs may each rely on the corresponding promise. -/
namespace Sudoku.Frontier.Offset.Fast
variable {ι : Type} {B : ι → ℕ} {x y z : ι → Bits} {g h : ι → Bool}

theorem test (guard : Fast B x (fun i => [g i]))
    (yes : Fast (B ∘ (@Subtype.val ι (fun i => g i = true))) (x ∘ Subtype.val) (y ∘ Subtype.val))
    (no : Fast (B ∘ (@Subtype.val ι (fun i => g i = false))) (x ∘ Subtype.val) (y ∘ Subtype.val)) :
    Fast B x y := by
  obtain ⟨sx,t,n,sn,ht⟩ := guard
  obtain ⟨_,p,m,⟨d,hd⟩,hp⟩ := yes
  obtain ⟨_,q,k,⟨e,he⟩,hq⟩ := no
  let b (i : ι) := if a : g i = true then m ⟨i,a⟩ else k ⟨i,Bool.eq_false_iff.mpr a⟩
  have chosen (i : ι) :
      Run (if g i then p else q) (x i) (y i) (b i) ∧
      b i ≤ (B i + 2) ^ max d e := by
    unfold b
    by_cases a : g i = true
    · rw [ite_eq_left a,dite_eq_left a]
      exact ⟨hp ⟨i,a⟩,(hd ⟨i,a⟩).trans (Nat.pow_le_pow_right (by simp) (le_max_left ..))⟩
    · rw [ite_eq_right a,dite_eq_right a]
      have r := Bool.eq_false_iff.mpr a
      exact ⟨hq ⟨i,r⟩,(he ⟨i,r⟩).trans (Nat.pow_le_pow_right (by simp) (le_max_right ..))⟩
  have sb : Small B b := ⟨max d e, fun i => (chosen i).2⟩
  refine ⟨sx,.test t p q,_,((sn.add sb).add (.const B 2)).add (.const B 10),?_⟩
  exact fun i => Run.test (ht i) (chosen i).1

theorem cond (guard : Fast B x (fun i => [g i])) (a : Fast B x y) (b : Fast B x z) :
    Fast B x (fun i => if g i then y i else z i) := by
  apply guard.test
  · apply (a.reindex Subtype.val).congr
    intro i
    simp [i.property]
  · apply (b.reindex Subtype.val).congr
    intro i
    simp [i.property]

theorem and (a : Fast B x (fun i => [g i])) (b : Fast B x (fun i => [h i])) :
    Fast B x (fun i => [g i && h i]) := by
  apply (a.cond b (Fast.const a.1 [false])).congr
  intro i
  cases g i <;> rfl

theorem or (a : Fast B x (fun i => [g i])) (b : Fast B x (fun i => [h i])) :
    Fast B x (fun i => [g i || h i]) := by
  apply (a.cond (Fast.const a.1 [true]) b).congr
  intro i
  cases g i <;> rfl

theorem not (a : Fast B x (fun i => [g i])) :
    Fast B x (fun i => [!(g i)]) := by
  apply (a.cond (Fast.const a.1 [false]) (Fast.const a.1 [true])).congr
  intro i
  cases g i <;> rfl

end Sudoku.Frontier.Offset.Fast
