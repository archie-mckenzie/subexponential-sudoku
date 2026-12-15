import Sudoku.Offset.SimplexSweepCore

/-! Generate the target universes in arithmetic requirement order. Stop
immediately once the size cap has been reached. Each internal node has
two children, so the number of recursive calls is twice the number of
outputs minus one. -/
namespace Sudoku.Frontier.SimplexSweepTargets

open Finset InputIndices
open PackedExceptionSchedule (ell degree)
open SimplexSweep (size)

section Walk
variable {I : Type*} [DecidableEq I]

/-- The second argument is the remaining allowance for chosen elements.
Return all choices together with the number of visits, including the root. -/
def walk : List I → ℕ → List (Finset I) × ℕ
  | [], _ => ([∅], 1)
  | _ :: _, 0 => ([∅], 1)
  | x :: xs, h+1 =>
    let skip := walk xs (h+1)
    let take := walk xs h
    (skip.1 ++ take.1.map (insert x), skip.2 + take.2 + 1)

theorem walk_nodes (xs : List I) (h : ℕ) :
    (walk xs h).2 + 1 = 2 * (walk xs h).1.length := by
  induction xs generalizing h with
  | nil => simp [walk]
  | cons x xs ih =>
    cases h with
    | zero => simp [walk]
    | succ h =>
      simp only [walk, List.length_append, List.length_map]
      have := ih h
      have := ih (h+1)
      omega

theorem mem_walk {xs : List I} (nd : xs.Nodup) (h : ℕ) (s : Finset I) :
    s ∈ (walk xs h).1 ↔ s ⊆ xs.toFinset ∧ s.card ≤ h := by
  induction xs generalizing h s with
  | nil =>
    simp [walk]
    rintro rfl
    simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    cases h with
    | zero =>
      simp [walk]
      rintro rfl
      simp
    | succ h =>
      simp only [walk, List.mem_append, List.mem_map, List.toFinset_cons]
      constructor
      · rintro (hs | ⟨t, ht, rfl⟩)
        · obtain ⟨sub, card⟩ := (ih tail _ _).mp hs
          exact ⟨sub.trans (subset_insert ..), card⟩
        · obtain ⟨sub, card⟩ := (ih tail _ _).mp ht
          exact ⟨insert_subset_insert x sub, (card_insert_le ..).trans (Nat.succ_le_succ card)⟩
      · rintro ⟨sub, card⟩
        by_cases hx : x ∈ s
        · have sub' : s.erase x ⊆ xs.toFinset := by
            intro i hi
            obtain ⟨ne, mem⟩ := mem_erase.mp hi
            exact (mem_insert.mp (sub mem)).resolve_left ne
          exact .inr ⟨s.erase x, (ih tail _ _).mpr
            ⟨sub', by rw [card_erase_of_mem hx]; omega⟩, insert_erase hx⟩
        · refine .inl ((ih tail _ _).mpr ⟨?_, card⟩)
          intro i hi
          exact (mem_insert.mp (sub hi)).resolve_left fun eq => hx (eq ▸ hi)

theorem walk_nodup {xs : List I} (nd : xs.Nodup) (h : ℕ) : (walk xs h).1.Nodup := by
  induction xs generalizing h with
  | nil => simp [walk]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have absent {a : ℕ} {s : Finset I} (hs : s ∈ (walk xs a).1) : x ∉ s :=
      fun mem => fresh (List.mem_toFinset.mp (((mem_walk tail _ _).mp hs).1 mem))
    cases h with
    | zero => simp [walk]
    | succ h =>
      simp only [walk]
      refine List.nodup_append.mpr ⟨ih tail _, List.Nodup.map_on ?_ (ih tail _), ?_⟩
      · intro s hs t ht eq
        simpa [absent hs, absent ht] using congrArg (fun u : Finset I => u.erase x) eq
      · intro s hs t ht eq
        obtain ⟨a, _, ha⟩ := List.mem_map.mp ht
        exact absent hs ((ha.trans eq.symm) ▸ mem_insert_self x a)

end Walk

/-- Public numeric order, without converting a finite set to an arbitrary list. -/
def requirements (b : ℕ) : List (Requirement b) :=
  (List.finRange (4 * b^4)).map (requirementEquiv b).symm

theorem requirements_nodup (b : ℕ) : (requirements b).Nodup :=
  (List.nodup_finRange _).map (requirementEquiv b).symm.injective

theorem requirements_all (b : ℕ) : (requirements b).toFinset = univ := by
  refine eq_univ_of_forall fun r => List.mem_toFinset.mpr ?_
  exact List.mem_map.mpr ⟨requirementEquiv b r, List.mem_finRange _, Equiv.symm_apply_apply ..⟩

def generate (b : ℕ) := walk (requirements b) (4 * ell (size b))

theorem output (b : ℕ) : (generate b).1.toFinset =
    CanonicalEnumeration.targets univ 4 (ell (size b)) := by
  ext s
  rw [generate, List.mem_toFinset, mem_walk (requirements_nodup b),
    requirements_all, CanonicalEnumeration.mem_targets]

theorem nodup (b : ℕ) : (generate b).1.Nodup :=
  walk_nodup (requirements_nodup b) _

theorem visits (b : ℕ) : (generate b).2 + 1 = 2 * (generate b).1.length :=
  walk_nodes ..

variable {b : ℕ}

theorem length_le (h : 4 * ell (size b) ≤ size b) :
    (generate b).1.length ≤ degree (size b)^ell (size b) := by
  rw [← List.toFinset_card_of_nodup (nodup b), output]
  refine (CanonicalEnumeration.targets_card_le_binomial ..).trans ?_
  rw [card_univ, card_requirement]
  exact (ContainerEntropy.four_uniform_budget _ _ (SimplexSweep.ell_pos _) h).le

theorem visits_le (h : 4 * ell (size b) ≤ size b) :
    (generate b).2 ≤ (2 * size b + 1) * degree (size b)^ell (size b) := by
  have pos := SimplexSweep.ell_pos (size b)
  have eq := visits b
  exact (show (generate b).2 ≤ 2 * (generate b).1.length by omega).trans
    (Nat.mul_le_mul (by omega) (length_le h))

section Transport
variable {E : Type*} [DecidableEq E]

omit [DecidableEq E] in
private theorem fold_cost {I : Type*} (recover : Finset I → Option (Finset E) × ℕ)
    (m : ℕ) (ys : List (Finset I)) :
    (CanonicalEnumeration.run recover m ys).2 =
      (ys.map fun y => (recover y).2 + 1).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [CanonicalEnumeration.run, List.map_cons, List.sum_cons, ih]

/-- The explicit traversal preserves both the set of retained covers and
the exact total charge of the original enumeration fold. -/
theorem run_eq (b : ℕ) (recover : Finset (Requirement b) → Option (Finset E) × ℕ)
    (m : ℕ) :
    let original := CanonicalEnumeration.run recover m
      (CanonicalEnumeration.targets univ 4 (ell (size b))).toList
    let actual := CanonicalEnumeration.run recover m (generate b).1
    actual.1.toFinset = original.1.toFinset ∧ actual.2 = original.2 := by
  dsimp only
  constructor
  · rw [CanonicalEnumeration.run_output, CanonicalEnumeration.run_output, output,
      toList_toFinset]
  · rw [fold_cost, fold_cost, ← List.sum_toFinset _ (nodup b), output, sum_map_toList]

end Transport
end Sudoku.Frontier.SimplexSweepTargets
