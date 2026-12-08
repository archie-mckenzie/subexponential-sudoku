import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Sudoku.ContainerDegree

/-!
# Greedy containers for a downward-closed finite family

The state, degree computation and deterministic query rule below are the
greedy sparsifier of Koana--Kumabe--Nederlof, Section 3.  This module counts
queries in the finite procedure; it does not identify those queries with
constant-time machine steps.
-/

namespace Sudoku.GreedyContainers

variable {E : Type*} [LinearOrder E]

def DownwardClosed (family : Finset (Finset E)) : Prop :=
  ∀ ⦃s⦄, s ∈ family → ∀ ⦃t⦄, t ⊆ s → t ∈ family

structure State (E : Type*) where
  accepted : Finset E
  rejected : Finset E

def small (family : Finset (Finset E)) (ell : ℕ) : Finset (Finset E) :=
  family.filter (fun s => s.card ≤ ell)

def candidates (family : Finset (Finset E)) (ell : ℕ) (st : State E) :
    Finset (Finset E) :=
  (small family ell).filter (fun t => st.accepted ⊆ t ∧ Disjoint t st.rejected)

def active (ground : Finset E) (family : Finset (Finset E)) (st : State E) :
    Finset E :=
  ground.filter (fun v => v ∉ st.accepted ∧ v ∉ st.rejected ∧
    insert v st.accepted ∈ family)

def degree (pool : Finset (Finset E)) (v : E) : ℕ :=
  (pool.filter (fun t => v ∈ t)).card

def minimizers (a : Finset E) (pool : Finset (Finset E)) (ha : a.Nonempty) :
    Finset E :=
  a.filter (fun v => degree pool v = (a.image (degree pool)).min' (ha.image _))

theorem minimizers_nonempty (a : Finset E) (pool : Finset (Finset E))
    (ha : a.Nonempty) : (minimizers a pool ha).Nonempty := by
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (a.image (degree pool)) (ha.image _))
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq⟩⟩

/-- Ties between minimum-degree elements are broken by the supplied order. -/
def query (a : Finset E) (pool : Finset (Finset E)) (ha : a.Nonempty) : E :=
  (minimizers a pool ha).min' (minimizers_nonempty a pool ha)

theorem query_mem (a : Finset E) (pool : Finset (Finset E)) (ha : a.Nonempty) :
    query a pool ha ∈ a :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem query_min (a : Finset E) (pool : Finset (Finset E)) (ha : a.Nonempty)
    (v : E) (hv : v ∈ a) : degree pool (query a pool ha) ≤ degree pool v := by
  have heq := (Finset.mem_filter.mp (Finset.min'_mem
    (minimizers a pool ha) (minimizers_nonempty a pool ha))).2
  change degree pool (query a pool ha) = _ at heq
  rw [heq]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)

def accept (st : State E) (v : E) : State E := ⟨insert v st.accepted, st.rejected⟩
def reject (st : State E) (v : E) : State E := ⟨st.accepted, insert v st.rejected⟩

/-- A fuel bound is used to keep the program visibly executable.  The later
termination theorem supplies `ground.card`, since every query disposes of
a previously undecided element. -/
def run (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) : ℕ → State E → State E × ℕ
  | 0, st => (st, 0)
  | fuel + 1, st =>
    let a := active ground family st
    if h : ell * d < a.card then
      let v := query a (candidates family ell st) (Finset.card_pos.mp (by omega))
      let next := if v ∈ target then accept st v else reject st v
      let result := run ground family ell d target fuel next
      (result.1, result.2 + 1)
    else (st, 0)

theorem queries_le_fuel (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) (fuel : ℕ) (st : State E) :
    (run ground family ell d target fuel st).2 ≤ fuel := by
  induction fuel generalizing st with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

theorem candidates_accept (family : Finset (Finset E)) (ell : ℕ) (st : State E)
    (v : E) : candidates family ell (accept st v) =
      (candidates family ell st).filter (fun t => v ∈ t) := by
  ext t
  simp [candidates, accept, Finset.insert_subset_iff, and_left_comm, and_comm, and_assoc]

theorem candidates_reject_subset (family : Finset (Finset E)) (ell : ℕ)
    (st : State E) (v : E) :
    candidates family ell (reject st v) ⊆ candidates family ell st := by
  intro t ht
  change t ∈ (small family ell).filter (fun t => st.accepted ⊆ t ∧ Disjoint t (insert v st.rejected)) at ht
  change t ∈ (small family ell).filter (fun t => st.accepted ⊆ t ∧ Disjoint t st.rejected)
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.1, ht.2.2.mono_right (Finset.subset_insert _ _)⟩

theorem active_covers (ground : Finset E) (family : Finset (Finset E))
    (hdown : DownwardClosed family) (target : Finset E) (ht : target ∈ family)
    (hU : target ⊆ ground) (st : State E) (hF : st.accepted ⊆ target)
    (hR : Disjoint target st.rejected) :
    target ⊆ st.accepted ∪ active ground family st := by
  intro v hv
  by_cases hf : v ∈ st.accepted
  · exact Finset.mem_union_left _ hf
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hU hv, hf, ?_, hdown ht (Finset.insert_subset hv hF)⟩
    exact fun hr => Finset.disjoint_left.mp hR hv hr

def Consistent (target : Finset E) (st : State E) : Prop :=
  st.accepted ⊆ target ∧ Disjoint target st.rejected

theorem run_progress (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) (fuel : ℕ) (st : State E) :
    st.accepted ⊆ (run ground family ell d target fuel st).1.accepted ∧
      st.rejected ⊆ (run ground family ell d target fuel st).1.rejected := by
  induction fuel generalizing st with
  | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | succ fuel ih =>
    simp only [run]
    split
    · split
      · exact ⟨(Finset.subset_insert _ _).trans (ih (accept st _)).1, (ih (accept st _)).2⟩
      · exact ⟨(ih (reject st _)).1, (Finset.subset_insert _ _).trans (ih (reject st _)).2⟩
    · exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem run_consistent (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) (fuel : ℕ) (st : State E)
    (h : Consistent target st) :
    Consistent target (run ground family ell d target fuel st).1 := by
  induction fuel generalizing st with
  | zero => exact h
  | succ fuel ih =>
    simp only [run]
    split
    · split
      · next hv => exact ih _ ⟨Finset.insert_subset hv h.1, h.2⟩
      · next hv =>
        apply ih
        exact ⟨h.1, Finset.disjoint_insert_right.mpr ⟨hv, h.2⟩⟩
    · exact h

/-- Replaying the final accepted answers reproduces the entire run. This is
the compression property: no rejected-answer transcript is needed to name
the output container. -/
theorem run_replay (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target replay : Finset E) (fuel : ℕ) (st : State E)
    (haccept : (run ground family ell d target fuel st).1.accepted ⊆ replay)
    (hreject : Disjoint replay (run ground family ell d target fuel st).1.rejected) :
    run ground family ell d replay fuel st =
      run ground family ell d target fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    by_cases ha : ell * d < (active ground family st).card
    · let v := query (active ground family st) (candidates family ell st)
        (Finset.card_pos.mp (by omega))
      by_cases hv : v ∈ target
      · dsimp only [v] at hv
        have hacc : (run ground family ell d target fuel (accept st v)).1.accepted ⊆
            replay := by simpa only [run, ha, ↓reduceDIte, ↓reduceIte, hv] using haccept
        have hrej : Disjoint replay
            (run ground family ell d target fuel (accept st v)).1.rejected := by
          simpa only [run, ha, ↓reduceDIte, ↓reduceIte, hv] using hreject
        have hv' : v ∈ replay := hacc ((run_progress ground family ell d target
          fuel (accept st v)).1 (Finset.mem_insert_self _ _))
        dsimp only [v] at hv'
        simpa only [run, ha, ↓reduceDIte, ↓reduceIte, hv, hv'] using
          congrArg (fun result : State E × ℕ => (result.1, result.2 + 1))
            (ih (accept st v) hacc hrej)
      · dsimp only [v] at hv
        have hacc : (run ground family ell d target fuel (reject st v)).1.accepted ⊆
            replay := by simpa only [run, ha, ↓reduceDIte, ↓reduceIte, hv] using haccept
        have hrej : Disjoint replay
            (run ground family ell d target fuel (reject st v)).1.rejected := by
          simpa only [run, ha, ↓reduceDIte, ↓reduceIte, hv] using hreject
        have hv' : v ∉ replay := by
          intro hmem
          exact Finset.disjoint_left.mp hrej hmem
            ((run_progress ground family ell d target fuel (reject st v)).2
              (Finset.mem_insert_self _ _))
        dsimp only [v] at hv'
        simpa only [run, ha, ↓reduceDIte, ↓reduceIte, hv, hv'] using
          congrArg (fun result : State E × ℕ => (result.1, result.2 + 1))
            (ih (reject st v) hacc hrej)
    · simp only [run, ha, ↓reduceDIte]

def remaining (ground : Finset E) (st : State E) : Finset E :=
  ground \ (st.accepted ∪ st.rejected)

theorem active_subset_remaining (ground : Finset E) (family : Finset (Finset E))
    (st : State E) : active ground family st ⊆ remaining ground st := by
  intro v hv
  simp only [active, Finset.mem_filter] at hv
  simp only [remaining, Finset.mem_sdiff, Finset.mem_union, not_or]
  exact ⟨hv.1, hv.2.1, hv.2.2.1⟩

theorem remaining_accept (ground : Finset E) (st : State E) (v : E) :
    remaining ground (accept st v) = (remaining ground st).erase v := by
  ext u
  simp [remaining, accept, and_left_comm, not_or]

theorem remaining_reject (ground : Finset E) (st : State E) (v : E) :
    remaining ground (reject st v) = (remaining ground st).erase v := by
  ext u
  simp [remaining, reject, and_left_comm, not_or]

theorem run_stops (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) (fuel : ℕ) (st : State E)
    (hfuel : (remaining ground st).card ≤ fuel) :
    (active ground family (run ground family ell d target fuel st).1).card ≤ ell * d := by
  induction fuel generalizing st with
  | zero =>
    have h := Finset.card_le_card (active_subset_remaining ground family st)
    simpa only [run] using (show (active ground family st).card ≤ ell * d by omega)
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i hactive
      have hv := active_subset_remaining ground family st
        (query_mem (active ground family st) (candidates family ell st)
          (Finset.card_pos.mp (by omega)))
      have hcard := Finset.card_erase_add_one hv
      split
      · apply ih
        rw [remaining_accept]
        omega
      · apply ih
        rw [remaining_reject]
        omega
    · rename_i hn
      exact Nat.le_of_not_gt hn

theorem candidates_nonempty (family : Finset (Finset E)) (ell : ℕ)
    (hdown : DownwardClosed family) (target : Finset E) (ht : target ∈ family)
    (st : State E) (h : Consistent target st) (hcard : st.accepted.card ≤ ell) :
    (candidates family ell st).Nonempty := by
  refine ⟨st.accepted, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hdown ht h.1, hcard⟩,
    Finset.Subset.refl _, h.2.mono_left h.1⟩

def Valid (family : Finset (Finset E)) (ell d : ℕ) (target : Finset E)
    (st : State E) : Prop :=
  Consistent target st ∧ st.accepted.card < ell ∧
    (candidates family ell st).card * d ^ st.accepted.card < d ^ ell

theorem valid_reject (family : Finset (Finset E)) (ell d : ℕ) (target : Finset E)
    (st : State E) (h : Valid family ell d target st) (v : E) (hv : v ∉ target) :
    Valid family ell d target (reject st v) := by
  refine ⟨⟨h.1.1, Finset.disjoint_insert_right.mpr ⟨hv, h.1.2⟩⟩, h.2.1, ?_⟩
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card
    (candidates_reject_subset family ell st v))).trans_lt h.2.2

theorem valid_accept (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hd : 0 < d) (hdown : DownwardClosed family)
    (target : Finset E) (ht : target ∈ family) (st : State E)
    (h : Valid family ell d target st) (ha : ell * d < (active ground family st).card)
    (v : E) (hv : v ∈ active ground family st) (hvt : v ∈ target)
    (hmin : ∀ u ∈ active ground family st,
      degree (candidates family ell st) v ≤ degree (candidates family ell st) u) :
    Valid family ell d target (accept st v) := by
  have hcon : Consistent target (accept st v) :=
    ⟨Finset.insert_subset hvt h.1.1, h.1.2⟩
  have hvnot : v ∉ st.accepted := (Finset.mem_filter.mp hv).2.1
  have hcard : (accept st v).accepted.card = st.accepted.card + 1 :=
    Finset.card_insert_of_notMem hvnot
  have hnewle : (accept st v).accepted.card ≤ ell := by
    rw [hcard]
    exact Nat.succ_le_of_lt h.2.1
  have hpool := candidates_nonempty family ell hdown target ht st h.1 h.2.1.le
  have hcontract := ContainerDegree.minimum_degree_contracts
    (candidates family ell st) (active ground family st) ell d
    (by
      intro t ht
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
    ha hpool v hv hmin
  change d * degree (candidates family ell st) v < _ at hcontract
  have hnewpotential : (candidates family ell (accept st v)).card *
      d ^ (accept st v).accepted.card < d ^ ell := by
    rw [candidates_accept, hcard, pow_succ]
    have hp := Nat.mul_lt_mul_of_pos_right hcontract (Nat.pow_pos (n := st.accepted.card) hd)
    have heq : ((candidates family ell st).filter (fun t => v ∈ t)).card =
        degree (candidates family ell st) v := rfl
    rw [heq]
    nlinarith [h.2.2]
  refine ⟨hcon, ?_, hnewpotential⟩
  have hpos := Finset.card_pos.mpr
    (candidates_nonempty family ell hdown target ht (accept st v) hcon hnewle)
  by_contra hnot
  have hge : ell ≤ (accept st v).accepted.card := by omega
  have hpow := Nat.pow_le_pow_right hd hge
  have hmul := Nat.le_mul_of_pos_left (d ^ (accept st v).accepted.card) hpos
  omega

theorem run_valid (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hd : 0 < d) (hdown : DownwardClosed family)
    (target : Finset E) (ht : target ∈ family) (fuel : ℕ) (st : State E)
    (h : Valid family ell d target st) :
    Valid family ell d target (run ground family ell d target fuel st).1 := by
  induction fuel generalizing st with
  | zero => exact h
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i ha
      split
      · rename_i hv
        apply ih
        exact valid_accept ground family ell d hd hdown target ht st h ha _
          (query_mem _ _ _) hv (query_min _ _ _)
      · rename_i hv
        exact ih _ (valid_reject family ell d target st h _ hv)
    · exact h

def initial : State E := ⟨∅, ∅⟩

def execute (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) : State E × ℕ :=
  run ground family ell d target ground.card initial

def fingerprint (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) : Finset E :=
  (execute ground family ell d target).1.accepted

def container (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) : Finset E :=
  let st := (execute ground family ell d target).1
  st.accepted ∪ active ground family st

/-- Only small members are used as fingerprints to enumerate containers. -/
def containers (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ) :
    Finset (Finset E) :=
  (family.filter (fun s => s.card < ell)).image (container ground family ell d)

theorem small_idempotent (family : Finset (Finset E)) (ell : ℕ) :
    small (small family ell) ell = small family ell := by
  ext s
  simp [small]

theorem candidates_small (family : Finset (Finset E)) (ell : ℕ) (st : State E) :
    candidates (small family ell) ell st = candidates family ell st := by
  simp only [candidates, small_idempotent]

theorem active_small (ground : Finset E) (family : Finset (Finset E))
    (ell : ℕ) (st : State E) (hcard : st.accepted.card < ell) :
    active ground (small family ell) st = active ground family st := by
  ext v
  simp only [active, small, Finset.mem_filter]
  have hc : (insert v st.accepted).card ≤ ell :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt hcard)
  simp [hc]

/-- Once the potential invariant is established, every membership query is
to a set of size at most `ell`. Hence the full downward-closed family can be
replaced by its small subfamily without changing the algorithm's output. -/
theorem run_small (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hd : 0 < d) (hdown : DownwardClosed family)
    (target : Finset E) (ht : target ∈ family) (fuel : ℕ) (st : State E)
    (h : Valid family ell d target st) :
    run ground (small family ell) ell d target fuel st =
      run ground family ell d target fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, active_small ground family ell st h.2.1, candidates_small]
    split
    · rename_i ha
      split
      · rename_i hv
        rw [ih _ (valid_accept ground family ell d hd hdown target ht st h ha _
          (query_mem _ _ _) hv (query_min _ _ _))]
      · rename_i hv
        rw [ih _ (valid_reject family ell d target st h _ hv)]
    · rfl

theorem execute_valid (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (hell : 0 < ell) (hd : 0 < d) (hdown : DownwardClosed family)
    (hsmall : (small family ell).card < d ^ ell)
    (target : Finset E) (ht : target ∈ family) :
    Valid family ell d target (execute ground family ell d target).1 := by
  apply run_valid ground family ell d hd hdown target ht ground.card initial
  refine ⟨⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩, ?_, ?_⟩
  · simpa [initial] using hell
  · simpa [candidates, initial] using hsmall

theorem execute_small (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (hell : 0 < ell) (hd : 0 < d) (hdown : DownwardClosed family)
    (hsmall : (small family ell).card < d ^ ell)
    (target : Finset E) (ht : target ∈ family) :
    execute ground (small family ell) ell d target = execute ground family ell d target := by
  apply run_small ground family ell d hd hdown target ht ground.card initial
  refine ⟨⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩, ?_, ?_⟩
  · simpa [initial] using hell
  · simpa [candidates, initial] using hsmall

theorem container_small_family (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hell : 0 < ell) (hd : 0 < d) (hdown : DownwardClosed family)
    (hsmall : (small family ell).card < d ^ ell)
    (target : Finset E) (ht : target ∈ family) :
    container ground (small family ell) ell d target = container ground family ell d target := by
  have hv := execute_valid ground family ell d hell hd hdown hsmall target ht
  simp only [container, execute_small ground family ell d hell hd hdown hsmall target ht,
    active_small ground family ell _ hv.2.1]

/-- The entire output family is unchanged when only the small members of the
input family are materialized. This removes any need for a full-family
enumeration in the container procedure itself. -/
theorem containers_small_family (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hell : 0 < ell) (hd : 0 < d) (hdown : DownwardClosed family)
    (hsmall : (small family ell).card < d ^ ell) :
    containers ground (small family ell) ell d = containers ground family ell d := by
  have hf : (small family ell).filter (fun s => s.card < ell) =
      family.filter (fun s => s.card < ell) := by
    ext s
    simp only [small, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩
  simp only [containers, hf]
  apply Finset.image_congr
  intro s hs
  exact container_small_family ground family ell d hell hd hdown hsmall s
    (Finset.mem_filter.mp hs).1

theorem execute_stops (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) :
    (active ground family (execute ground family ell d target).1).card ≤ ell * d := by
  apply run_stops
  simp [remaining, initial]

theorem container_covers (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hdown : DownwardClosed family)
    (target : Finset E) (ht : target ∈ family) (hU : target ⊆ ground) :
    target ⊆ container ground family ell d target := by
  have hc := run_consistent ground family ell d target ground.card initial
    ⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩
  exact active_covers ground family hdown target ht hU _ hc.1 hc.2

theorem execute_replay (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) :
    execute ground family ell d (fingerprint ground family ell d target) =
      execute ground family ell d target := by
  apply run_replay
  · exact Finset.Subset.refl _
  · have hc := run_consistent ground family ell d target ground.card initial
      ⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩
    exact hc.2.mono_left hc.1

theorem container_replay (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (target : Finset E) :
    container ground family ell d (fingerprint ground family ell d target) =
      container ground family ell d target := by
  simp only [container, execute_replay]

theorem container_small (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hell : 0 < ell) (hd : 0 < d) (hdown : DownwardClosed family)
    (hsmall : (small family ell).card < d ^ ell)
    (target : Finset E) (ht : target ∈ family) (hU : target ⊆ ground) :
    container ground family ell d target ⊆ ground ∧
      (container ground family ell d target).card < 2 * ell * d := by
  have hv := execute_valid ground family ell d hell hd hdown hsmall target ht
  have hstop := execute_stops ground family ell d target
  constructor
  · apply Finset.union_subset
    · exact hv.1.1.trans hU
    · exact Finset.filter_subset _ _
  · have hcard := Finset.card_union_le (execute ground family ell d target).1.accepted
      (active ground family (execute ground family ell d target).1)
    change ((execute ground family ell d target).1.accepted ∪
      active ground family (execute ground family ell d target).1).card < _
    have hd' : 1 ≤ d := hd
    have hmul := Nat.mul_le_mul_left ell hd'
    nlinarith [hv.2.1]

/-- The complete finite container guarantee, proved from the actual greedy
procedure. Each member of the downward-closed family is preserved in a
small output; the number of outputs is bounded by the small-family count. -/
theorem container_lemma (ground : Finset E) (family : Finset (Finset E))
    (ell d : ℕ) (hell : 0 < ell) (hd : 0 < d) (hdown : DownwardClosed family)
    (hsub : ∀ s ∈ family, s ⊆ ground)
    (hsmall : (small family ell).card < d ^ ell) :
    (containers ground family ell d).card < d ^ ell ∧
      (∀ C ∈ containers ground family ell d, C ⊆ ground ∧ C.card < 2 * ell * d) ∧
      ∀ S ∈ family, ∃ C ∈ containers ground family ell d, S ⊆ C := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (containers ground family ell d).card ≤
          (family.filter (fun s => s.card < ell)).card := Finset.card_image_le
      _ ≤ (small family ell).card := by
        apply Finset.card_le_card
        intro s hs
        obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hs, hc.le⟩
      _ < d ^ ell := hsmall
  · intro C hC
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hC
    have hm := (Finset.mem_filter.mp hS).1
    exact container_small ground family ell d hell hd hdown hsmall S hm (hsub S hm)
  · intro S hS
    have hv := execute_valid ground family ell d hell hd hdown hsmall S hS
    refine ⟨container ground family ell d S, ?_,
      container_covers ground family ell d hdown S hS (hsub S hS)⟩
    apply Finset.mem_image.mpr
    refine ⟨fingerprint ground family ell d S, ?_, container_replay _ _ _ _ _⟩
    exact Finset.mem_filter.mpr ⟨hdown hS hv.1.1, hv.2.1⟩

end Sudoku.GreedyContainers
