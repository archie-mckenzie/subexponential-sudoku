import Sudoku.Offset.SimplexRateChoices

/-! A bounded traversal of the terms surviving the jet truncation. A call
returns its subsets and the number of visited nodes. The bound counts the
root and every child, including branches omitting a direction. -/

namespace Sudoku.Frontier.SimplexRateEnum
open Finset SimplexRateChoices
variable {I : Type*} [DecidableEq I] (cost : I → ℕ)

/-- Budget H is strict. Including a direction costs its prescribed weight. -/
def run : List I → ℕ → List (Finset I) × ℕ
  | [], H => (if 0 < H then [∅] else [], 1)
  | i :: l, H =>
      let x := run l H
      if cost i < H then
        let y := run l (H - cost i)
        (x.1 ++ y.1.map (insert i), x.2 + y.2 + 1)
      else (x.1, x.2+1)

theorem spec {l : List I} (nd : l.Nodup) (H : ℕ) (s : Finset I) :
    s ∈ (run cost l H).1 ↔ s ⊆ l.toFinset ∧ (∑ i ∈ s, cost i) < H := by
  induction l generalizing H s with
  | nil =>
      by_cases hp : 0 < H
      · simp [run, hp]
        exact fun h => h ▸ by simpa
      · simp [run, hp]; omega
  | cons i l ih =>
      obtain ⟨ni,lt⟩ := List.nodup_cons.mp nd
      have hn : i ∉ l.toFinset := by simpa
      simp only [run, List.toFinset_cons]
      constructor
      · split
        · intro hs
          rcases List.mem_append.mp hs with e | e
          · obtain ⟨inc, budget⟩ := (ih lt _ _).mp e
            exact ⟨inc.trans (subset_insert _ _), budget⟩
          · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
            obtain ⟨inc, budget⟩ := (ih lt _ _).mp ha
            refine ⟨insert_subset_insert i inc, ?_⟩
            rw [sum_insert (fun h => hn (inc h))]
            omega
        · intro hs
          obtain ⟨inc, budget⟩ := (ih lt _ _).mp hs
          exact ⟨inc.trans (subset_insert _ _), budget⟩
      · rintro ⟨inc, budget⟩
        by_cases hs : i ∈ s
        · have he : s.erase i ⊆ l.toFinset := by
            intro j hj
            exact (mem_insert.mp (inc (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
          have hb := add_sum_erase s cost hs
          rw [ite_eq_left (show cost i < H by omega)]
          exact List.mem_append.mpr (.inr (List.mem_map.mpr
            ⟨s.erase i, (ih lt _ _).mpr ⟨he,by omega⟩, insert_erase hs⟩))
        · have he : s ⊆ l.toFinset := by
            intro j hj
            exact (mem_insert.mp (inc hj)).resolve_left fun e => hs (e ▸ hj)
          have hmem := (ih lt H s).mpr ⟨he,budget⟩
          split
          · exact List.mem_append.mpr (.inl hmem)
          · exact hmem

theorem nodup {l : List I} (nd : l.Nodup) (H : ℕ) : (run cost l H).1.Nodup := by
  induction l generalizing H with
  | nil => rw [run]; split <;> simp
  | cons i l ih =>
      obtain ⟨ni,lt⟩ := List.nodup_cons.mp nd
      have fresh {s : Finset I} {a : ℕ} (hs : s ∈ (run cost l a).1) : i ∉ s := by
        intro hi
        exact ni (List.mem_toFinset.mp (((spec cost lt _ _).mp hs).1 hi))
      rw [run]
      dsimp only
      split
      · refine List.nodup_append.mpr ⟨ih lt _, List.Nodup.map_on ?_ (ih lt _),?_⟩
        · intro s hs t ht h
          simpa [fresh hs, fresh ht] using congrArg (fun u : Finset I => u.erase i) h
        · intro s hs s' he eq
          subst s'
          obtain ⟨t,_,e⟩ := List.mem_map.mp he
          exact fresh hs (e ▸ mem_insert_self i t)
      · exact ih lt _

theorem nodes (l : List I) {H : ℕ} (hp : 0 < H) :
    0 < (run cost l H).1.length ∧
    (run cost l H).2 ≤ (l.length + 1) * (run cost l H).1.length := by
  induction l generalizing H with
  | nil => simp [run, hp]
  | cons i l ih =>
      obtain ⟨h1,b1⟩ := ih hp
      simp only [run, List.length_cons]
      split
      · next ht =>
          obtain ⟨h2,b2⟩ := ih (show 0 < H - cost i by omega)
          simp only [List.length_append, List.length_map]
          exact ⟨by omega, by nlinarith⟩
      · exact ⟨h1, by dsimp; nlinarith⟩

variable [Fintype I]

theorem complete (H : ℕ) :
    (run cost univ.toList H).1.toFinset =
      univ.filter (fun s : Finset I => (∑ i ∈ s, cost i) < H) := by
  ext s
  rw [List.mem_toFinset, spec cost (nodup_toList _)]
  simp

theorem evaluate {K : Type*} [AddCommMonoid K] (H : ℕ) (f : Finset I → K) :
    ((run cost univ.toList H).1.map f).sum =
      ∑ s ∈ univ.filter (fun s : Finset I => (∑ i ∈ s, cost i) < H), f s := by
  rw [← List.sum_toFinset _ (nodup cost (nodup_toList _) _), complete]

theorem budget (H R E L : ℕ) (hp : 0 < H) (hr : 0 < R) (hpos : ∀ i, 0 < cost i)
    (e : (univ.filter fun i => cost i < R).card ≤ E)
    (l : (univ.filter fun i => R ≤ cost i).card ≤ L) :
    (run cost univ.toList H).2 ≤ (Fintype.card I+1) * (count E H * count L (H/R)) := by
  have h := (nodes cost univ.toList hp).2
  rw [length_toList, card_univ, ← List.toFinset_card_of_nodup (nodup cost (nodup_toList _) _),
    complete] at h
  have hc := general H R E L hr cost hpos e l
  rw [Fintype.card_subtype] at hc
  exact h.trans (Nat.mul_le_mul_left _ hc)

end Sudoku.Frontier.SimplexRateEnum
