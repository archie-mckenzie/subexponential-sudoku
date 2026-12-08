import Sudoku.GreedyContainers
import OAI.Algorithms.SubexponentialSAT.Subexp.MinimumProgram

/-!
# Concrete minimum-degree selection for the container procedure

The fixed upstream minimum program is applied to prepared unary degree
records. The proofs below identify its returned index with the exact query
used by `GreedyContainers`, including its deterministic tie-breaking rule,
and bound actual instruction transitions. Building those records and the
outer accepted/rejected-set loop are separate program obligations.
-/

namespace Sudoku.GreedyContainerProgram

open OAI.Algorithms.SubexponentialSAT
open Subexp

variable {E : Type*} [LinearOrder E]

theorem choose_score_le (score : E → ℕ) (a : E) (tail : List E)
    (y : E) (hy : y ∈ a :: tail) :
    score (NaturalAssignment.chooseMinNat score a tail) ≤ score y := by
  induction tail generalizing a y with
  | nil =>
    have : y = a := by simpa using hy
    subst y
    simp [NaturalAssignment.chooseMinNat]
  | cons b bs ih =>
    let c := NaturalAssignment.chooseMinNat score b bs
    have hc : ∀ y ∈ b :: bs, score c ≤ score y := fun y hy => ih b y hy
    by_cases h : score a ≤ score c
    · simp only [NaturalAssignment.chooseMinNat, show score a ≤
        score (NaturalAssignment.chooseMinNat score b bs) from h, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact h.trans (hc y hy)
    · simp only [NaturalAssignment.chooseMinNat, show ¬ score a ≤
        score (NaturalAssignment.chooseMinNat score b bs) from h, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (lt_of_not_ge h).le
      · exact hc y hy

theorem choose_tie_le (score : E → ℕ) (a : E) (tail : List E)
    (hsorted : (a :: tail).Pairwise (· ≤ ·)) (y : E) (hy : y ∈ a :: tail)
    (heq : score y = score (NaturalAssignment.chooseMinNat score a tail)) :
    NaturalAssignment.chooseMinNat score a tail ≤ y := by
  induction tail generalizing a y with
  | nil =>
    have : y = a := by simpa using hy
    subst y
    simp [NaturalAssignment.chooseMinNat]
  | cons b bs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    let c := NaturalAssignment.chooseMinNat score b bs
    by_cases h : score a ≤ score c
    · simp only [NaturalAssignment.chooseMinNat, show score a ≤
        score (NaturalAssignment.chooseMinNat score b bs) from h, ↓reduceIte] at heq ⊢
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact hhead y hy
    · simp only [NaturalAssignment.chooseMinNat, show ¬ score a ≤
        score (NaturalAssignment.chooseMinNat score b bs) from h, ↓reduceIte] at heq ⊢
      rcases List.mem_cons.mp hy with rfl | hy
      · exact False.elim (h heq.le)
      · exact ih b htail y hy heq

/-- The measured earliest-minimum program implements exactly the query
used by the already-verified greedy container construction. -/
theorem choose_eq_query (pool : Finset (Finset E)) (a : E) (tail : List E)
    (hsorted : (a :: tail).Pairwise (· ≤ ·)) :
    NaturalAssignment.chooseMinNat (GreedyContainers.degree pool) a tail =
      GreedyContainers.query (a :: tail).toFinset pool (by simp) := by
  let selected := NaturalAssignment.chooseMinNat (GreedyContainers.degree pool) a tail
  let q := GreedyContainers.query (a :: tail).toFinset pool (by simp)
  have hselected : selected ∈ (a :: tail).toFinset :=
    List.mem_toFinset.mpr (NaturalAssignment.chooseMinNat_mem _ _ _)
  have hq : q ∈ (a :: tail).toFinset := GreedyContainers.query_mem _ _ _
  have hmin := choose_score_le (GreedyContainers.degree pool) a tail q
    (List.mem_toFinset.mp hq)
  have hqmin := GreedyContainers.query_min (a :: tail).toFinset pool (by simp)
    selected hselected
  have hsame : GreedyContainers.degree pool selected = GreedyContainers.degree pool q :=
    Nat.le_antisymm hmin hqmin
  apply le_antisymm
  · exact choose_tie_le _ a tail hsorted q (List.mem_toFinset.mp hq) hsame.symm
  · apply Finset.min'_le
    refine Finset.mem_filter.mpr ⟨hselected, ?_⟩
    have hqm := Finset.min'_mem (GreedyContainers.minimizers
      (a :: tail).toFinset pool (by simp)) (GreedyContainers.minimizers_nonempty _ _ _)
    exact hsame.trans (Finset.mem_filter.mp hqm).2

def degreeRecords (pool : Finset (Finset E)) (candidates : List E) : List (List Bool) :=
  candidates.map (fun v => UnaryCompare.encode (GreedyContainers.degree pool v))

def preparedInput (pool : Finset (Finset E)) (candidates : List E) : List Bool :=
  ProgramEncoding.encodeRecords (degreeRecords pool candidates)

theorem canonical_input (records : List (List Bool)) :
    (MinimumProgram.inputState records).withPC (some MinimumProgram.program.entry) =
      BitProgram.initial MinimumProgram.program (ProgramEncoding.encodeRecords records) := by
  unfold MinimumProgram.inputState RecordPrograms.state MinimumProgram.emptyData
    StructuredProgram.State.withPC BitProgram.initial
  congr 1
  · funext i
    fin_cases i <;> simp [MinimumProgram.ports]
  · funext i
    fin_cases i <;> simp [MinimumProgram.ports, MinimumProgram.program,
      StructuredCalls.compiled]

theorem degree_le_pool (pool : Finset (Finset E)) (v : E) :
    GreedyContainers.degree pool v ≤ pool.card := Finset.card_filter_le _ _

theorem degree_sum_le (pool : Finset (Finset E)) (candidates : List E) :
    (candidates.map (GreedyContainers.degree pool)).sum ≤ candidates.length * pool.card := by
  induction candidates with
  | nil => simp
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := degree_le_pool pool a
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Actual source-program execution, including the finite call and halt.
The input already contains degree records; their production is not charged
by this theorem. -/
theorem select_query_runs (pool : Finset (Finset E)) (a : E) (tail : List E)
    (hsorted : (a :: tail).Pairwise (· ≤ ·)) :
    ∃ e : MinimumProgram.Data, ∃ k < (a :: tail).length,
      BitProgram.RunsIn MinimumProgram.program
        (500 * ((a :: tail).length * (pool.card + 1)) ^ 2)
        ((MinimumProgram.inputState (degreeRecords pool (a :: tail))).withPC
          (some MinimumProgram.program.entry)) (e.withPC none) ∧
      (e.stacks 7).length = k ∧
      (a :: tail)[k]? = some (GreedyContainers.query (a :: tail).toFinset pool (by simp)) := by
  obtain ⟨e, k, hk, hrun, hout, hlookup⟩ :=
    MinimumProgram.program_candidates (GreedyContainers.degree pool) a tail
  have hsum := degree_sum_le pool (a :: tail)
  have hbound : GreedyContainers.degree pool a +
      (tail.map (GreedyContainers.degree pool)).sum + tail.length + 1 ≤
        (a :: tail).length * (pool.card + 1) := by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨e, k, hk, hrun.mono (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hbound 2)), hout, ?_⟩
  rwa [choose_eq_query pool a tail hsorted] at hlookup

theorem select_query_initial_runs (pool : Finset (Finset E)) (a : E) (tail : List E)
    (hsorted : (a :: tail).Pairwise (· ≤ ·)) :
    ∃ e : MinimumProgram.Data, ∃ k < (a :: tail).length,
      BitProgram.RunsIn MinimumProgram.program
        (500 * ((a :: tail).length * (pool.card + 1)) ^ 2)
        (BitProgram.initial MinimumProgram.program (preparedInput pool (a :: tail)))
        (e.withPC none) ∧ (e.stacks 7).length = k ∧
      (a :: tail)[k]? = some (GreedyContainers.query (a :: tail).toFinset pool (by simp)) := by
  simpa only [canonical_input, preparedInput] using select_query_runs pool a tail hsorted

/-- The same selection computation executes on the existing primitive tape
machine. Its compiler overhead is a fixed constant for this one program,
independent of the family, the candidate list, and the Sudoku instance. -/
theorem select_query_primitive (pool : Finset (Finset E)) (a : E) (tail : List E)
    (hsorted : (a :: tail).Pairwise (· ≤ ·)) :
    ∃ e : MinimumProgram.Data, ∃ k < (a :: tail).length,
      Computation.RunsIn (BitProgram.primitive MinimumProgram.program).step
        (BitProgram.primitiveOverhead MinimumProgram.program *
          (500 * ((a :: tail).length * (pool.card + 1)) ^ 2))
        ((BitProgram.primitive MinimumProgram.program).init (preparedInput pool (a :: tail)))
        (BitProgram.primitiveCfg MinimumProgram.program (e.withPC none)) ∧
      (e.stacks 7).length = k ∧
      (a :: tail)[k]? = some (GreedyContainers.query (a :: tail).toFinset pool (by simp)) := by
  obtain ⟨e, k, hk, hrun, hout, hlookup⟩ := select_query_initial_runs pool a tail hsorted
  exact ⟨e, k, hk, by simpa only [BitProgram.primitive_initial] using
    BitProgram.primitive_execution MinimumProgram.program hrun, hout, hlookup⟩

end Sudoku.GreedyContainerProgram
