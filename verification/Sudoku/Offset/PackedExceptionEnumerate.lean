import Sudoku.SmallFamilyEnumeration

/-! Sparsifying a family with a supplied additive objective. The small
canonical sets used by the greedy procedure are recovered by the subset
DP on targets of at most `k * ell` elements. -/
namespace Sudoku.Frontier.PackedExceptionEnumerate

open CanonicalCover

variable {E U : Type*} [LinearOrder E] [DecidableEq U]

noncomputable def containers (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (ground : Finset U) (k ell d : ℕ) : Finset (Finset E) :=
  GreedyContainers.containers available
    (SmallFamilyEnumeration.enumerate available edge weight ground k ell).1.toFinset ell d

/-- Every weighted canonical solution lies in one of the generated containers,
including canonical solutions larger than the materialized fingerprints. -/
theorem container_spec (available : Finset E) (edge : E → Finset U)
    (weight : E → ℕ) (ground : Finset U) (k ell d : ℕ)
    (sep : Separates available weight) (hell : 0 < ell) (hd : 0 < d)
    (hin : ∀ e ∈ available, edge e ⊆ ground)
    (hwidth : ∀ e ∈ available, (edge e).card ≤ k)
    (hbudget : (∑ j ∈ Finset.range (k * ell + 1), ground.card.choose j) < d ^ ell) :
    (containers available edge weight ground k ell d).card < d^ell ∧
      (∀ C ∈ containers available edge weight ground k ell d,
        C ⊆ available ∧ C.card < 2*ell*d) ∧
      ∀ S ∈ family available edge weight, ∃ C ∈ containers available edge weight ground k ell d,
        S ⊆ C := by
  let F := family available edge weight
  have down : GreedyContainers.DownwardClosed F :=
    fun _ hs _ ht => family_downwardClosed available edge weight hs ht
  have bound : (GreedyContainers.small F ell).card < d ^ ell :=
    (small_family_card_le_binomial available edge weight sep ground k ell hin hwidth).trans_lt
      hbudget
  have eq : containers available edge weight ground k ell d =
      GreedyContainers.containers available F ell d := by
    unfold containers
    rw [SmallFamilyEnumeration.enumerate_correct available edge weight sep ground k ell hin hwidth]
    exact GreedyContainers.containers_small_family available F ell d hell hd down bound
  rw [eq]
  exact GreedyContainers.container_lemma available F ell d hell hd down
    (fun s hs => ((mem_family available edge weight s).mp hs).1) bound

end Sudoku.Frontier.PackedExceptionEnumerate
