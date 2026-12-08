import Sudoku.CanonicalFamilyPreparedCorrectness

/-!
# Polynomial bit-length envelope for the outer canonical stage

`fields` counts the actual words copied into the core, including two copies
of the target stream. Its bound uses the framed target encoding and the raw
edge/weight record encoding. The final arithmetic theorem combines separate
constructor, setup and call/capture charges. It makes no execution claim;
the outer stage supplies those charges from its concrete program traces.
-/

namespace Sudoku.OuterCanonicalBudget

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilySemantics

variable {m N : ℕ}

abbrev size (m B N ell : ℕ) : ℕ :=
  CanonicalFamilyPreparedCorrectness.sizeBound m B N ell

/-- Sum of source lengths for the seven preserving copies into the core. -/
def fields (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (ell : ℕ) : ℕ :=
  2 * (ProgramEncoding.encodeRecords (masks states)).length +
    (Subexp.SelectorProgram.rawRecords
      (records edge CanonicalWeightBits.word (List.finRange m))).length +
    m + (2 * m + 2) + (2 * m + 1) + (ell + 1)

def bound (m B N ell : ℕ) : ℕ :=
  1000000000000000000 * size m B N ell ^ 7

/-- The copied lengths agree with the actual membership, sentinel, finite
budget and threshold words, regardless of their membership-bit values. -/
theorem fields_eq_lengths (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (ell : ℕ) (initial threshold : List Bool)
    (hlen : initial.length = m) (hthreshold : threshold.length = ell + 1) :
    2 * (ProgramEncoding.encodeRecords (masks states)).length +
      (Subexp.SelectorProgram.rawRecords
        (records edge CanonicalWeightBits.word (List.finRange m))).length +
      initial.length + (CoverSentinelProgram.word m).length +
      (CoverFiniteBudgetProgram.word m).length + threshold.length =
        fields edge states ell := by
  simp only [fields, hlen, hthreshold, CoverSentinelProgram.word_length,
    CoverFiniteBudgetProgram.word_length]

theorem targets_length_le (states : List (Finset (Fin N))) :
    (ProgramEncoding.encodeRecords (masks states)).length ≤
      1 + (2 * N + 2) * states.length := by
  simpa only [masks_length] using
    ProgramEncoding.encodeRecords_length_le (masks states) N
      (CanonicalFamilyRepresentations.masks_width states)

theorem family_length_le (edge : Fin m → Finset (Fin N)) :
    (Subexp.SelectorProgram.rawRecords
      (records edge CanonicalWeightBits.word (List.finRange m))).length ≤
        m * (2 * N + 2 * (m + 1) + 2) := by
  have h := AssociativeScanBound.rawRecords_length_le N (m + 1)
    (records edge CanonicalWeightBits.word (List.finRange m))
    (fun pair hp => ⟨(CanonicalFamilyRepresentations.record_edge_length edge pair hp).le,
      (CanonicalFamilyRepresentations.record_weight_length edge pair hp).le⟩)
  simpa only [CanonicalFamilyRepresentations.records_length] using h

/-- All copied bits occupy a quadratic envelope in the same size parameter
used by the complete canonical-family core. -/
theorem fields_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (ell : ℕ) :
    fields edge states ell ≤ 100 * size m states.length N ell ^ 2 := by
  let Z := size m states.length N ell
  have hZ : 0 < Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  have hZ1 : 1 ≤ Z := by omega
  have hZ2 : Z ≤ Z ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 2)
  have hOne2 : 1 ≤ Z ^ 2 := hZ1.trans hZ2
  have hm : m ≤ Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  have hB : states.length ≤ Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  have hN : N + 1 ≤ Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  have hNm : N + m + 2 ≤ Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  have hG : (ProgramEncoding.encodeRecords (masks states)).length ≤ 3 * Z ^ 2 := by
    calc
      _ ≤ 1 + (2 * N + 2) * states.length := targets_length_le states
      _ ≤ 1 + (2 * Z) * Z := by
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul (by omega) hB
      _ ≤ 3 * Z ^ 2 := by nlinarith
  have hF : (Subexp.SelectorProgram.rawRecords
      (records edge CanonicalWeightBits.word (List.finRange m))).length ≤ 2 * Z ^ 2 := by
    calc
      _ ≤ m * (2 * N + 2 * (m + 1) + 2) := family_length_le edge
      _ ≤ Z * (2 * Z) := Nat.mul_le_mul hm (by omega)
      _ = 2 * Z ^ 2 := by ring
  have htail : m + (2 * m + 2) + (2 * m + 1) + (ell + 1) ≤ 2 * Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  change fields edge states ell ≤ 100 * Z ^ 2
  unfold fields
  omega

/-- Arithmetic bound for the exact component shapes supplied by the outer
constructors, seven-copy setup, and prepared core-call/capture wrapper. -/
theorem combined_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (ell : ℕ) :
    1000 * (m + 1) +
      ((7 * fields edge states ell + 37) +
        (10 * CanonicalFamilyPreparedCorrectness.sourceBudget m states.length N ell +
          9 * (64 * (fields edge states ell + 1)) + 229)) ≤
      bound m states.length N ell := by
  let Z := size m states.length N ell
  have hZ : 0 < Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  have hm : m + 1 ≤ Z := by
    dsimp [Z, size, CanonicalFamilyPreparedCorrectness.sizeBound]
    omega
  have h17 : Z ≤ Z ^ 7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 7)
  have h27 : Z ^ 2 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ (by decide : 2 ≤ 7)
  have hm7 : m + 1 ≤ Z ^ 7 := hm.trans h17
  have hOne7 : 1 ≤ Z ^ 7 := (by omega : 1 ≤ Z).trans h17
  have hfields : fields edge states ell ≤ 100 * Z ^ 7 :=
    (fields_le edge states ell).trans (Nat.mul_le_mul_left 100 h27)
  change 1000 * (m + 1) +
    ((7 * fields edge states ell + 37) +
      (10 * (10000000000000000 * Z ^ 7) +
        9 * (64 * (fields edge states ell + 1)) + 229)) ≤
      1000000000000000000 * Z ^ 7
  omega

/-- A caller can apply the polynomial envelope directly to its three actual
transition counts. No count is identified with a wished-for runtime. -/
theorem sum_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (ell constructors setup capture : ℕ)
    (hc : constructors ≤ 1000 * (m + 1))
    (hs : setup ≤ 7 * fields edge states ell + 37)
    (hr : capture ≤
      10 * CanonicalFamilyPreparedCorrectness.sourceBudget m states.length N ell +
        9 * (64 * (fields edge states ell + 1)) + 229) :
    constructors + (setup + capture) ≤ bound m states.length N ell := by
  exact (Nat.add_le_add hc (Nat.add_le_add hs hr)).trans (combined_le edge states ell)

theorem bound_eq (m B N ell : ℕ) :
    bound m B N ell =
      1000000000000000000 * (m + B + N + (2 * m + 2) + (ell + 1) + 2) ^ 7 := rfl

end Sudoku.OuterCanonicalBudget
