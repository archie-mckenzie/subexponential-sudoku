import Sudoku.Offset.OffsetBorderDefs

/-! Incremental enumeration without the full powerset. Each intermediate
list injects into the final set of allowed directions. -/
namespace Sudoku.Frontier.Offset.Border
open Finset
variable {D A : Type} [DecidableEq D] [Fintype D] [Fintype A]
  (e : Fin (Fintype.card D) ≃ D) (d : D → ℕ) (H : ℕ)

def branch (d : D → ℕ) (H : ℕ) (u : D) (t : Finset D) :=
  if (∑ i ∈ t, d i) + d u < H then [t, insert u t] else [t]

def stage : ℕ → List (Finset D)
  | 0 => if 0 < H then [∅] else []
  | j+1 =>
    let l := stage j
    if hj : j < Fintype.card D then l.flatMap (branch d H (e ⟨j,hj⟩)) else l

theorem advance (j : ℕ) (hj : j < Fintype.card D) :
    stage e d H (j+1) = (stage e d H j).flatMap (branch d H (e ⟨j,hj⟩)) := by
  rw [stage,dite_eq_left hj]

omit [Fintype D] in
theorem branch_mem (u : D) (t s : Finset D) :
    s ∈ branch d H u t ↔ s = t ∨ (∑ i ∈ t, d i) + d u < H ∧ s = insert u t := by
  unfold branch
  split <;> simp_all

theorem stage_mem (j : ℕ) (hj : j ≤ Fintype.card D) (t : Finset D) :
    t ∈ stage e d H j ↔ (∑ i ∈ t, d i) < H ∧ ∀ i ∈ t, (e.symm i).val < j := by
  induction j generalizing t with
  | zero =>
    by_cases ht : t = ∅
    · subst t
      simp [stage]
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr ht
    simp [stage,ht]; exact fun _ => ⟨z,hz⟩
  | succ j ih =>
    let u := e ⟨j,hj⟩
    have eu : (e.symm u).val = j := by simp [u]
    have uniq (i : D) (h : (e.symm i).val = j) : i = u :=
      e.symm.injective (Fin.ext (h.trans eu.symm))
    rw [advance e d H j hj,List.mem_flatMap]
    constructor
    · rintro ⟨s,hs,h⟩
      obtain ⟨ht,lo⟩ := (ih (Nat.le_of_lt hj) s).mp hs
      have hu : u ∉ s := fun h => by have := lo u h; omega
      rcases (branch_mem d H u s t).mp h with rfl | ⟨hc,rfl⟩
      · exact ⟨ht, fun i hi => Nat.lt_succ_of_lt (lo i hi)⟩
      · rw [sum_insert hu,Nat.add_comm]
        refine ⟨hc,fun i hi => ?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact Nat.lt_succ_of_le eu.le
        · exact Nat.lt_succ_of_lt (lo i hi)
    · rintro ⟨ht,lo⟩
      have lowers (i : D) (hi : i ∈ t) (hne : i ≠ u) : (e.symm i).val < j := by
        have := lo i hi
        have h := mt (uniq i) hne
        omega
      by_cases hu : u ∈ t
      · have he : (∑ i ∈ t.erase u, d i) + d u = ∑ i ∈ t, d i :=
          sum_erase_add _ _ hu
        exact ⟨t.erase u,(ih (Nat.le_of_lt hj) _).mpr ⟨by omega,fun i hi =>
          lowers i (mem_of_mem_erase hi) (ne_of_mem_erase hi)⟩,
          (branch_mem d H u _ t).mpr (.inr ⟨he.trans_lt ht,(insert_erase hu).symm⟩)⟩
      · exact ⟨t,(ih (Nat.le_of_lt hj) _).mpr
          ⟨ht,fun i hi => lowers i hi (fun h => hu (h ▸ hi))⟩,
          (branch_mem d H u _ t).mpr (.inl rfl)⟩

theorem stage_nodup (j : ℕ) (hj : j ≤ Fintype.card D) :
    (stage e d H j).Nodup := by
  induction j with
  | zero => unfold stage; split <;> simp
  | succ j ih =>
    let u := e ⟨j,hj⟩
    let l := stage e d H j
    have absent (s : Finset D) (hs : s ∈ l) : u ∉ s := by
      intro h
      have := ((stage_mem e d H j (Nat.le_of_lt hj) s).mp hs).2 _ h
      simp [u] at this
    have orig (s w : Finset D) (hs : s ∈ l) (hw : w ∈ branch d H u s) :
        w.erase u = s := by
      rcases (branch_mem d H u s w).mp hw with rfl | ⟨_,rfl⟩
      · exact erase_eq_of_notMem (absent _ hs)
      · exact erase_insert (absent _ hs)
    rw [advance e d H j hj,List.nodup_flatMap]
    constructor
    · intro t ht
      have h : t ≠ insert u t := fun eq => absent _ ht (eq ▸ mem_insert_self _ _)
      unfold branch
      split <;> simp [show e ⟨j,hj⟩ = u from rfl,h]
    · apply List.Pairwise.imp_of_mem _ (ih (Nat.le_of_lt hj))
      intro s t hs ht hst a ha hb
      exact hst ((orig s a hs ha).symm.trans (orig t a ht hb))

def allSets : List (Allowed d H) :=
  (stage e d H (Fintype.card D)).attach.map fun t =>
    ⟨t.val,((stage_mem e d H _ le_rfl _).mp t.property).1⟩

theorem sets_nodup : (allSets e d H).Nodup := by
  unfold allSets
  apply List.Nodup.map
  · exact fun _ _ h => Subtype.ext (congrArg (fun x : Allowed d H => x.val) h)
  · exact (stage_nodup e d H _ le_rfl).attach

theorem sets_complete (t : Allowed d H) : t ∈ allSets e d H := by
  have h := (stage_mem e d H _ le_rfl t.val).mpr ⟨t.property, fun i _ => (e.symm i).isLt⟩
  exact List.mem_map.mpr ⟨⟨t.val,h⟩, List.mem_attach ..,rfl⟩

open scoped Classical
theorem sets_size (A : Type) [Fintype A] (j : ℕ) (hj : j ≤ Fintype.card D) :
    (stage e d H j).length ≤ Fintype.card (Term A d H) := by
  let l := stage e d H j
  let f (t : ↥l.toFinset) : Term A d H :=
    ⟨⟨t.val,((stage_mem e d H j hj _).mp (List.mem_toFinset.mp t.property)).1⟩,
      ⟨(fun _ => false,fun _ => false),fun _ => rfl⟩⟩
  rw [← List.toFinset_card_of_nodup (stage_nodup e d H j hj),← Fintype.card_coe]
  exact Fintype.card_le_of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun z : Term A d H => z.1.val) h))
end Sudoku.Frontier.Offset.Border
