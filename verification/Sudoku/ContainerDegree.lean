import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Degree contraction in a greedy container step

Double-counting the incidences of the small candidate sets yields a strictly
contracting affirmative branch whenever there are more than `ell * d` active
elements. These statements are finite combinatorial facts and do not assume
an oracle or a running-time estimate.
-/

namespace Sudoku.ContainerDegree

open scoped BigOperators

variable {E : Type*} [DecidableEq E]

/-- The number of current candidate sets containing an element. -/
def degree (P : Finset (Finset E)) (v : E) : ℕ :=
  (P.filter (fun T => v ∈ T)).card

/-- Count active incidences by elements and then by candidate sets. -/
theorem sum_degree (P : Finset (Finset E)) (A : Finset E) :
    (∑ v ∈ A, degree P v) = ∑ T ∈ P, (A.filter (fun v => v ∈ T)).card := by
  simp only [degree, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Every candidate has at most `ell` active incidences. -/
theorem sum_degree_le (P : Finset (Finset E)) (A : Finset E) (ell : ℕ)
    (hwidth : ∀ T ∈ P, T.card ≤ ell) :
    (∑ v ∈ A, degree P v) ≤ ell * P.card := by
  rw [sum_degree]
  calc
    _ ≤ ∑ T ∈ P, ell := by
      apply Finset.sum_le_sum
      intro T hT
      apply le_trans _ (hwidth T hT)
      apply Finset.card_le_card
      intro v hv
      exact (Finset.mem_filter.mp hv).2
    _ = _ := by simp [Nat.mul_comm]

/-- The least-degree active element cuts the candidate count by a factor
strictly greater than `d` on an affirmative branch. -/
theorem minimum_degree_contracts (P : Finset (Finset E)) (A : Finset E)
    (ell d : ℕ) (hwidth : ∀ T ∈ P, T.card ≤ ell)
    (hactive : ell * d < A.card) (hnonempty : P.Nonempty)
    (v : E) (_hv : v ∈ A) (hmin : ∀ u ∈ A, degree P v ≤ degree P u) :
    d * degree P v < P.card := by
  have hsum := sum_degree_le P A ell hwidth
  have hlower : A.card * degree P v ≤ ∑ u ∈ A, degree P u := by
    calc
      _ = ∑ _u ∈ A, degree P v := by simp
      _ ≤ _ := Finset.sum_le_sum hmin
  have hprod : A.card * degree P v ≤ ell * P.card := hlower.trans hsum
  have hpos : 0 < P.card := Finset.card_pos.mpr hnonempty
  by_cases hz : degree P v = 0
  · simpa [hz] using hpos
  · have hdpos : 0 < degree P v := Nat.pos_of_ne_zero hz
    by_contra hnot
    have hge : P.card ≤ d * degree P v := Nat.le_of_not_gt hnot
    have hmul := Nat.mul_le_mul_left ell hge
    have hstrict := Nat.mul_lt_mul_of_pos_right hactive hdpos
    nlinarith

/-- A suitable next query exists whenever the active set exceeds the stopping
threshold and there remains at least one candidate. -/
theorem exists_low_degree (P : Finset (Finset E)) (A : Finset E)
    (ell d : ℕ) (hwidth : ∀ T ∈ P, T.card ≤ ell)
    (hactive : ell * d < A.card) (hnonempty : P.Nonempty) :
    ∃ v ∈ A, d * degree P v < P.card := by
  by_contra hnot
  push Not at hnot
  have hsum := sum_degree_le P A ell hwidth
  have hlower : A.card * P.card ≤ d * ∑ v ∈ A, degree P v := by
    calc
      _ = ∑ _v ∈ A, P.card := by simp
      _ ≤ ∑ v ∈ A, d * degree P v := Finset.sum_le_sum hnot
      _ = _ := by rw [Finset.mul_sum]
  have hupper := Nat.mul_le_mul_left d hsum
  have hstrict := Nat.mul_lt_mul_of_pos_right hactive
    (Finset.card_pos.mpr hnonempty)
  nlinarith

/-- A positive candidate pool and the multiplicative potential invariant
prevent the fingerprint from reaching the cutoff. -/
theorem fingerprint_lt (d ell count fingerprint : ℕ)
    (hd : 0 < d) (hcount : 0 < count)
    (hpotential : count * d ^ fingerprint < d ^ ell) :
    fingerprint < ell := by
  by_contra hnot
  have hle : ell ≤ fingerprint := Nat.le_of_not_gt hnot
  have hpow : d ^ ell ≤ d ^ fingerprint := pow_le_pow_right' hd hle
  have hscale : d ^ fingerprint ≤ count * d ^ fingerprint := by
    simpa only [one_mul] using
      Nat.mul_le_mul_right (d ^ fingerprint) (show 1 ≤ count from hcount)
  exact Nat.not_lt_of_ge (hpow.trans hscale) hpotential

/-- Accepting an answer multiplies the fingerprint factor by `d`, which the
strict degree contraction pays for. -/
theorem accept_potential (d ell oldCount newCount fingerprint : ℕ)
    (hd : 0 < d) (hcontract : newCount * d < oldCount)
    (hpotential : oldCount * d ^ fingerprint < d ^ ell) :
    newCount * d ^ (fingerprint + 1) < d ^ ell := by
  calc
    _ = (newCount * d) * d ^ fingerprint := by
      rw [pow_succ]
      ac_rfl
    _ < oldCount * d ^ fingerprint :=
      Nat.mul_lt_mul_of_pos_right hcontract (Nat.pow_pos hd)
    _ < _ := hpotential

/-- Rejecting an answer only removes candidates and leaves the fingerprint
factor unchanged. -/
theorem reject_potential (d ell oldCount newCount fingerprint : ℕ)
    (hcontract : newCount ≤ oldCount)
    (hpotential : oldCount * d ^ fingerprint < d ^ ell) :
    newCount * d ^ fingerprint < d ^ ell :=
  (Nat.mul_le_mul_right _ hcontract).trans_lt hpotential

end Sudoku.ContainerDegree
