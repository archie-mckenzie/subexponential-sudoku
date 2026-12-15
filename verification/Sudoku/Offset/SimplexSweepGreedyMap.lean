import Sudoku.GreedyContainers

/-! The numbered greedy machine and the native placement procedure follow
the same query path when their vertex orders agree. -/
namespace Sudoku.Frontier.SimplexSweepGreedy

open Finset GreedyContainers

variable {E F : Type*} [LinearOrder E] [LinearOrder F]

def liftRows (e : E ≃o F) (rows : Finset (Finset E)) : Finset (Finset F) :=
  rows.image (fun s => s.image e)

theorem liftRows_injective (e : E ≃o F) : Function.Injective (liftRows e) :=
  image_injective (image_injective e.injective)

theorem liftRows_card (e : E ≃o F) (rows : Finset (Finset E)) :
    (liftRows e rows).card = rows.card :=
  card_image_of_injective _ (image_injective e.injective)

theorem liftRows_symm (e : E ≃o F) (rows : Finset (Finset E)) :
    liftRows e.symm (liftRows e rows) = rows := by
  simp [liftRows, image_image, Function.comp_def]

private theorem mem_numbered (e : E ≃o F) (s : Finset E) (x : E) :
    e x ∈ s.image e ↔ x ∈ s := by
  simp

theorem mem_liftRows (e : E ≃o F) (rows : Finset (Finset E)) (s : Finset E) :
    s.image e ∈ liftRows e rows ↔ s ∈ rows := by
  simp [liftRows, image_inj e.injective]

private def liftState (e : E ≃o F) (st : State E) : State F :=
  ⟨st.accepted.image e, st.rejected.image e⟩

private theorem active_mem (ground : Finset E) (rows : Finset (Finset E)) (st : State E)
    (v : E) :
    v ∈ active ground rows st ↔
    v ∈ ground ∧ v ∉ st.accepted ∧ v ∉ st.rejected ∧ insert v st.accepted ∈ rows :=
  mem_filter

private theorem active_map (e : E ≃o F) (ground : Finset E) (rows : Finset (Finset E))
    (st : State E) :
    active (ground.image e) (liftRows e rows) (liftState e st) =
      (active ground rows st).image e := by
  ext v
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [mem_numbered, active_mem, active_mem]
  simp only [liftState, mem_numbered, ← image_insert, mem_liftRows]

private theorem candidates_map (e : E ≃o F) (rows : Finset (Finset E))
    (ell : ℕ) (st : State E) :
    candidates (liftRows e rows) ell (liftState e st) =
      liftRows e (candidates rows ell st) := by
  simp only [candidates, small, liftRows, liftState, filter_image,
    card_image_of_injective _ e.injective, image_subset_image_iff e.injective,
    disjoint_image e.injective]

private theorem degree_map (e : E ≃o F) (rows : Finset (Finset E)) (v : E) :
    degree (liftRows e rows) (e v) = degree rows v := by
  simp only [degree, liftRows, filter_image, mem_numbered,
    card_image_of_injective _ (image_injective e.injective)]

private theorem minimizers_map (e : E ≃o F) (a : Finset E) (rows : Finset (Finset E))
    (ha : a.Nonempty) :
    minimizers (a.image e) (liftRows e rows) (ha.image e) =
      (minimizers a rows ha).image e := by
  simp only [minimizers, filter_image, image_image, Function.comp_def, degree_map]

private theorem query_map (e : E ≃o F) (a : Finset E) (rows : Finset (Finset E))
    (ha : (a.image e).Nonempty) :
    query (a.image e) (liftRows e rows) ha = e (query a rows ha.of_image) := by
  have hm := minimizers_map e a rows ha.of_image
  simp only [query, hm, min'_image e.monotone]

private theorem run_map (e : E ≃o F) (ground : Finset E) (rows : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) (fuel : ℕ) (st : State E) :
    (run (ground.image e) (liftRows e rows) ell d (target.image e) fuel (liftState e st)).1 =
      liftState e (run ground rows ell d target fuel st).1 := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : ell * d < (active ground rows st).card
    · have ht : ell * d < ((active ground rows st).image e).card := by
        rwa [card_image_of_injective _ e.injective]
      simp only [run, active_map, candidates_map, ht, h, ↓reduceDIte, query_map, mem_numbered]
      split
      · simpa only [accept, liftState, image_insert] using ih (accept st _)
      · simpa only [reject, liftState, image_insert] using ih (reject st _)
    · have ht : ¬ ell * d < ((active ground rows st).image e).card := by
        rwa [card_image_of_injective _ e.injective]
      simp only [run, active_map, ht, h, ↓reduceDIte]

theorem container_map (e : E ≃o F) (ground : Finset E) (rows : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) :
    container (ground.image e) (liftRows e rows) ell d (target.image e) =
      (container ground rows ell d target).image e := by
  have eq : (initial : State F) = liftState e initial := by simp [initial, liftState]
  have em := run_map e ground rows ell d target ground.card initial
  rw [← eq] at em
  simp only [container, execute, card_image_of_injective _ e.injective, em,
    active_map, image_union]
  rfl

theorem containers_map (e : E ≃o F) (ground : Finset E) (rows : Finset (Finset E))
    (ell d : ℕ) :
    containers (ground.image e) (liftRows e rows) ell d =
      liftRows e (containers ground rows ell d) := by
  simp only [containers, liftRows, filter_image, card_image_of_injective _ e.injective,
    image_image, Function.comp_def]
  exact image_congr (fun target _ => container_map e ground rows ell d target)

end Sudoku.Frontier.SimplexSweepGreedy
