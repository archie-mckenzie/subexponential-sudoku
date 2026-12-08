import Sudoku.CanonicalDPBackendSemantics
import Sudoku.FinMaskSelection

/-!
# Canonical covers returned by the concrete mask controller

All candidates retain their original `Fin m` positions. The finite-set
meaning of the executing DP is used at every deletion query, including
queries whose membership words contain incompatible or previously deleted
candidates. The final mask denotes the unique optimum for its target.
-/

namespace Sudoku.CanonicalMaskRecoveryCorrectness

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilySemantics
open FinMaskSelection

abbrev Word := List Bool

/-- The semantic result of the native callback. Kept independent of its
machine module to avoid an import cycle. -/
def recover (sentinel : Word) (states : List Word) (family : List (Word × Word))
    (selection initialBudget target : Word) : Option Word :=
  if CanonicalDPRecoverySource.backend sentinel states target family initialBudget selection then
    some (RecoveryProgramSemantics.run
      (CanonicalDPRecoverySource.backend sentinel states target family
        (CanonicalDPRecoverySource.optimumWord sentinel states target family selection))
      [] selection)
  else none

/-- Transport the already verified deletion search from natural-number
positions to the fixed finite candidate type. This theorem has no machine
cost premise; its semantic backend premise is discharged by the DP below. -/
theorem solve_finset_correct {m : ℕ} (backend : Word → Bool)
    (initial result : Word) (P : Finset (Fin m) → Prop)
    (hlen : initial.length = m)
    (hbackend : ∀ bits, bits.length = m →
      (backend bits = true ↔ ∃ chosen ⊆ decode m bits, P chosen))
    (hresult : RecoveryProgramSemantics.solve backend initial = some result) :
    decode m result ⊆ decode m initial ∧ P (decode m result) := by
  have hcorrect : ∀ available ⊆ RecoveryProgramMask.selected initial,
      backend (RecoveryProgramMask.maskOf initial.length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ m ∧ P (ofIndices m chosen) := by
    intro available havailable
    have hbound : ∀ i ∈ available, i < m := by
      intro i hi
      have h := RecoveryProgramMask.mem_selected_lt_length (havailable hi)
      simpa only [hlen] using h
    have hm : (RecoveryProgramMask.maskOf initial.length available).length = m := by
      simp only [RecoveryProgramMask.maskOf_length, hlen]
    have hdecode : decode m (RecoveryProgramMask.maskOf initial.length available) =
        ofIndices m available := by
      rw [hlen]
      exact decode_maskOf m available hbound
    rw [hbackend _ hm]
    constructor
    · rintro ⟨chosen, hchosen, hp⟩
      refine ⟨indices chosen, ?_, ?_, ?_⟩
      · exact (indices_subset_iff chosen available).2
          (by simpa only [hdecode] using hchosen)
      · exact (indices_card chosen).le.trans
          ((Finset.card_le_univ chosen).trans_eq (Fintype.card_fin m))
      · simpa only [ofIndices_indices] using hp
    · rintro ⟨chosen, hchosen, _, hp⟩
      refine ⟨ofIndices m chosen, ?_, hp⟩
      rw [hdecode]
      exact ofIndices_mono hchosen
  obtain ⟨hsub, _, hp⟩ := RecoveryProgramSemantics.solve_some_correct backend initial result
    m (fun chosen => P (ofIndices m chosen)) hcorrect hresult
  exact ⟨ofIndices_mono hsub, hp⟩

open CanonicalDPBackendSemantics

/-- Deletion at the physically returned optimum produces a cover of the
queried target and attains the minimum among the original available indices.
The only DP hypotheses concern the finite state basis and binary weights. -/
theorem run_correct {m N : ℕ} (sentinel : Word)
    (edge : Fin m → Finset (Fin N)) (words : Fin m → Word) (weight : Fin m → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N)) (initial : Word)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states)
    (hfinite : value sentinel states target edge words (List.finRange m) initial <
      BinaryArithmetic.toNat sentinel) :
    let result := RecoveryProgramSemantics.run
      (CanonicalDPRecoverySource.backend sentinel (masks states) (mask target)
        (records edge words (List.finRange m))
        (CanonicalDPRecoverySource.optimumWord sentinel (masks states) (mask target)
          (records edge words (List.finRange m)) initial)) [] initial
    result.length = m ∧
      CanonicalCover.covered edge (decode m result) = target ∧
      CanonicalCover.IsCanonical (decode m initial) edge weight (decode m result) ∧
      CanonicalCover.cost weight (decode m result) =
        value sentinel states target edge words (List.finRange m) initial := by
  let budget := CanonicalDPRecoverySource.optimumWord sentinel (masks states) (mask target)
    (records edge words (List.finRange m)) initial
  let backend := CanonicalDPRecoverySource.backend sentinel (masks states) (mask target)
    (records edge words (List.finRange m)) budget
  let result := RecoveryProgramSemantics.run backend [] initial
  have hclosed' : ∀ e ∈ List.finRange m, ∀ s ∈ states, s \ edge e ∈ states := by
    intro e _ s hs
    exact hclosed e s hs
  have hb : backend initial = true :=
    CanonicalDPRecoverySource.backend_self sentinel (masks states) (mask target)
      (records edge words (List.finRange m)) initial
  have hsolve : RecoveryProgramSemantics.solve backend initial = some result := by
    simp only [RecoveryProgramSemantics.solve, hb, ↓reduceIte, result]
  have hcorrect : ∀ bits, bits.length = m → (backend bits = true ↔
      ∃ chosen ⊆ decode m bits, CanonicalCover.covered edge chosen = target ∧
        CanonicalCover.cost weight chosen ≤ BinaryArithmetic.toNat budget) := by
    intro bits hbits
    exact backend_correct_available sentinel edge words weight hweight states target
      (List.finRange m) bits budget (List.nodup_finRange m) hclosed' htarget
      (decode m bits) (selected_eq_restricted target edge bits hbits) hfinite
  obtain ⟨hsub, hcover, hcost⟩ := solve_finset_correct backend initial result
    (fun chosen => CanonicalCover.covered edge chosen = target ∧
      CanonicalCover.cost weight chosen ≤ BinaryArithmetic.toNat budget)
    hlen hcorrect hsolve
  have hcosteq : CanonicalCover.cost weight (decode m result) =
      value sentinel states target edge words (List.finRange m) initial := by
    apply Nat.le_antisymm hcost
    exact optimum_le_cost_available sentinel edge words weight hweight states target
      (List.finRange m) initial (List.nodup_finRange m) hclosed' htarget
      (decode m initial) (selected_eq_restricted target edge initial hlen)
      hfinite (decode m result) hsub hcover
  refine ⟨(RecoveryProgramSemantics.solve_some_length backend initial result hsolve).trans hlen,
    hcover, ?_, hcosteq⟩
  exact canonical_of_optimum sentinel edge words weight hweight states target
    (List.finRange m) initial (List.nodup_finRange m) hclosed' htarget
    (decode m initial) (selected_eq_restricted target edge initial hlen)
    hfinite (decode m result) hsub hcover hcosteq

/-- Every successful native callback returns a canonical exact-union cover.
The first comparison is numerical against the largest finite budget. -/
theorem recover_some_correct {m N : ℕ} (sentinel initialBudget : Word)
    (edge : Fin m → Finset (Fin N)) (words : Fin m → Word) (weight : Fin m → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N)) (initial result : Word)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states)
    (hbudget : BinaryArithmetic.toNat initialBudget + 1 = BinaryArithmetic.toNat sentinel)
    (hresult : recover sentinel (masks states) (records edge words (List.finRange m))
      initial initialBudget (mask target) = some result) :
    result.length = m ∧
      CanonicalCover.covered edge (decode m result) = target ∧
      CanonicalCover.IsCanonical (decode m initial) edge weight (decode m result) ∧
      CanonicalCover.cost weight (decode m result) =
        value sentinel states target edge words (List.finRange m) initial := by
  unfold recover at hresult
  split at hresult
  · next hflag =>
    have hfinite := (CanonicalDPRecoverySource.backend_finite_iff sentinel
      (masks states) (mask target) (records edge words (List.finRange m))
      initialBudget initial hbudget).mp hflag
    have hr := run_correct sentinel edge words weight hweight states target initial
      hlen hclosed htarget hfinite
    have heq := Option.some.inj hresult
    dsimp only at hr
    simpa only [heq] using hr
  · cases hresult

/-- Any available cover below the sentinel makes the concrete first query
succeed; no optimum or canonical-cover oracle is assumed. -/
theorem recover_exists_of_cover {m N : ℕ} (sentinel initialBudget : Word)
    (edge : Fin m → Finset (Fin N)) (words : Fin m → Word) (weight : Fin m → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N)) (initial : Word)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states)
    (hbudget : BinaryArithmetic.toNat initialBudget + 1 = BinaryArithmetic.toNat sentinel)
    (chosen : Finset (Fin m)) (hchosen : chosen ⊆ decode m initial)
    (hcover : CanonicalCover.covered edge chosen = target)
    (hcost : CanonicalCover.cost weight chosen < BinaryArithmetic.toNat sentinel) :
    ∃ result, recover sentinel (masks states) (records edge words (List.finRange m))
      initial initialBudget (mask target) = some result := by
  have hclosed' : ∀ e ∈ List.finRange m, ∀ s ∈ states, s \ edge e ∈ states := by
    intro e _ s hs
    exact hclosed e s hs
  have hmin := optimum_minimal_available sentinel edge words weight hweight states target
    (List.finRange m) initial (List.nodup_finRange m) hclosed' htarget
    (decode m initial) (selected_eq_restricted target edge initial hlen)
    chosen hchosen hcover hcost
  have hflag := (CanonicalDPRecoverySource.backend_finite_iff sentinel
    (masks states) (mask target) (records edge words (List.finRange m))
    initialBudget initial hbudget).mpr (hmin.trans_lt hcost)
  simp only [recover, hflag, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Stable explicit weights distinguish every two candidate subfamilies. -/
theorem stable_separates {m : ℕ} (available : Finset (Fin m)) :
    CanonicalCover.Separates available CanonicalWeights.weight := by
  intro left _ right _ heq
  exact CanonicalWeights.total_injective heq

/-- The direct binary weight words have the same fixed-index interpretation
in all membership restrictions, and every subset sum is below the sentinel. -/
theorem stable_cost_lt {m : ℕ} (chosen : Finset (Fin m)) :
    CanonicalCover.cost CanonicalWeights.weight chosen <
      BinaryArithmetic.toNat (CoverSentinelProgram.word m) :=
  SmallCoverDPCapped.canonical_total_lt_sentinel chosen

/-- A successful callback using the concrete global weights is the unique
canonical cover of its queried target. -/
theorem canonical_recover_correct {m N : ℕ}
    (edge : Fin m → Finset (Fin N)) (states : List (Finset (Fin N)))
    (target : Finset (Fin N)) (initial result : Word) (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states)
    (hresult : recover (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m))
      initial (CoverFiniteBudgetProgram.word m) (mask target) = some result) :
    result.length = m ∧
      CanonicalCover.covered edge (decode m result) = target ∧
      CanonicalCover.IsCanonical (decode m initial) edge CanonicalWeights.weight
        (decode m result) ∧
      ∀ chosen, CanonicalCover.IsCanonical (decode m initial) edge
        CanonicalWeights.weight chosen → CanonicalCover.covered edge chosen = target →
        decode m result = chosen := by
  obtain ⟨hr, hc, hcanon, _⟩ := recover_some_correct (CoverSentinelProgram.word m)
    (CoverFiniteBudgetProgram.word m) edge CanonicalWeightBits.word CanonicalWeights.weight
    CanonicalWeightBits.word_value states target initial result hlen hclosed htarget
    (by rw [CoverSentinelProgram.word_value]; exact CoverFiniteBudgetProgram.word_value_succ m)
    hresult
  refine ⟨hr, hc, hcanon, ?_⟩
  intro chosen hchosen hcover
  exact CanonicalCover.union_injective (decode m initial) edge CanonicalWeights.weight
    (stable_separates _) hcanon hchosen (hc.trans hcover.symm)

/-- Every canonical cover whose target is enumerated is recovered, using the
same stable candidate numbering as the full family input. -/
theorem canonical_recover_complete {m N : ℕ}
    (edge : Fin m → Finset (Fin N)) (states : List (Finset (Fin N)))
    (target : Finset (Fin N)) (initial : Word) (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (chosen : Finset (Fin m))
    (hchosen : CanonicalCover.IsCanonical (decode m initial) edge CanonicalWeights.weight chosen)
    (hcover : CanonicalCover.covered edge chosen = target) :
    recover (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m))
      initial (CoverFiniteBudgetProgram.word m) (mask target) =
        some (RecoveryProgramMask.maskOf m (indices chosen)) := by
  obtain ⟨result, hresult⟩ := recover_exists_of_cover (CoverSentinelProgram.word m)
    (CoverFiniteBudgetProgram.word m) edge CanonicalWeightBits.word CanonicalWeights.weight
    CanonicalWeightBits.word_value states target initial hlen hclosed htarget
    (by rw [CoverSentinelProgram.word_value]; exact CoverFiniteBudgetProgram.word_value_succ m)
    chosen hchosen.1 hcover (stable_cost_lt chosen)
  obtain ⟨hr, _, _, huniq⟩ := canonical_recover_correct edge states target initial result
    hlen hclosed htarget hresult
  have heq := huniq chosen hchosen hcover
  have hmask := maskOf_indices_decode result hr
  rw [heq] at hmask
  exact hresult.trans (congrArg some hmask.symm)

/-- An emitted mask determines its queried target by its covered union.
Consequently distinct generated targets cannot emit duplicate cover words. -/
theorem recovered_target_injective {m N : ℕ}
    (edge : Fin m → Finset (Fin N)) (states : List (Finset (Fin N)))
    (initial result : Word) (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (left right : Finset (Fin N)) (hleft : left ∈ states) (hright : right ∈ states)
    (hl : recover (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m))
      initial (CoverFiniteBudgetProgram.word m) (mask left) = some result)
    (hr : recover (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m))
      initial (CoverFiniteBudgetProgram.word m) (mask right) = some result) :
    left = right :=
  (canonical_recover_correct edge states left initial result hlen hclosed hleft hl).2.1.symm.trans
    (canonical_recover_correct edge states right initial result hlen hclosed hright hr).2.1

end Sudoku.CanonicalMaskRecoveryCorrectness
