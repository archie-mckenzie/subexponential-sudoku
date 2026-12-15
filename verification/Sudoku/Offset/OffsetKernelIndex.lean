import Sudoku.Offset.OffsetKernelBase
import Sudoku.Offset.OffsetTest
import Sudoku.Offset.OffsetTab

/-! Invert the supplied enumeration by scanning every admissible
index once and emitting only the index of the matching word. -/
namespace Sudoku.Frontier.Offset.Kernel

private theorem pick {α : Type} [DecidableEq α] (f : α → Bits)
    (y : α) (l : List α) (h : l.Nodup) :
    (l.flatMap fun a => if a = y then f a else []) =
      if y ∈ l then f y else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,ih hl]
    by_cases he : a = y
    · subst a; simp [ha]
    · simp [he, Ne.symm he]

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {A : ι → Type} [∀ i, Fintype (A i)]

theorem Domain.index (d : Domain B x A) {z : ∀ i, A i}
    (hz : Fast B x (fun i => d.rep i (z i))) :
    Fast B x (fun i => unary ((d.enum i).symm (z i)).val) := by
  let J := Σ i, Fin (Fintype.card (A i))
  let π : J → ι := fun j => j.1
  have w := Fast.refl d.atIdx.1
  have same := d.atIdx.eq (w.fst.trans (hz.reindex π))
  let f i (a : Fin (Fintype.card (A i))) :=
    if a = (d.enum i).symm (z i) then unary a.val else []
  apply (Fast.tabFin f d.card ((same.cond w.snd (Fast.const w.1 [])).congr ?_)).congr
  · intro i
    simp only [f]
    rw [pick (fun a => unary a.val) _ _ (List.nodup_finRange _)]
    simp
  · intro j
    simp only [f, Function.comp_apply, π, decide_eq_true_eq,
      (d.inj j.1).eq_iff, ← Equiv.eq_symm_apply]

end Sudoku.Frontier.Offset.Kernel
