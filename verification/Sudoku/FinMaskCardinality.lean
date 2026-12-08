import Sudoku.FinMaskSelection

/-!
# Cover cardinalities counted by native membership masks

The support filter scans Boolean bits, including records whose payloads
have been reversed by the native framing routines. Counting true bits is
exactly the cardinality of the decoded fixed-index candidate family.
-/

namespace Sudoku.FinMaskCardinality

open FinMaskSelection

theorem selectedFrom_card_count (offset : ℕ) (bits : List Bool) :
    (RecoveryProgramMask.selectedFrom offset bits).card = bits.count true := by
  induction bits generalizing offset with
  | nil => simp [RecoveryProgramMask.selectedFrom]
  | cons bit bits ih =>
      cases bit <;>
        simp [RecoveryProgramMask.selectedFrom, RecoveryProgramMask.offset_notMem_tail,
          ih, List.count_cons]

theorem selected_card_count (bits : List Bool) :
    (RecoveryProgramMask.selected bits).card = bits.count true :=
  selectedFrom_card_count 0 bits

theorem decode_card_count {m : ℕ} (bits : List Bool) (hlen : bits.length = m) :
    (decode m bits).card = bits.count true := by
  rw [decode_card bits hlen, selected_card_count]

theorem decode_card_reverse_count {m : ℕ} (bits : List Bool)
    (hlen : bits.length = m) :
    (decode m bits).card = bits.reverse.count true := by
  rw [List.count_reverse, decode_card_count bits hlen]

theorem decode_reverse_card {m : ℕ} (bits : List Bool) (hlen : bits.length = m) :
    (decode m bits.reverse).card = (decode m bits).card := by
  rw [decode_card_count bits.reverse (by simpa only [List.length_reverse] using hlen),
    List.count_reverse, decode_card_count bits hlen]

@[simp] theorem maskOf_indices_length {m : ℕ} (chosen : Finset (Fin m)) :
    (RecoveryProgramMask.maskOf m (indices chosen)).length = m :=
  RecoveryProgramMask.maskOf_length m (indices chosen)

@[simp] theorem maskOf_indices_count {m : ℕ} (chosen : Finset (Fin m)) :
    (RecoveryProgramMask.maskOf m (indices chosen)).count true = chosen.card := by
  have h := decode_card_count (RecoveryProgramMask.maskOf m (indices chosen))
    (maskOf_indices_length chosen)
  simpa only [decode_maskOf_indices] using h.symm

@[simp] theorem maskOf_indices_reverse_length {m : ℕ} (chosen : Finset (Fin m)) :
    (RecoveryProgramMask.maskOf m (indices chosen)).reverse.length = m := by
  rw [List.length_reverse, maskOf_indices_length]

@[simp] theorem maskOf_indices_reverse_count {m : ℕ} (chosen : Finset (Fin m)) :
    (RecoveryProgramMask.maskOf m (indices chosen)).reverse.count true = chosen.card := by
  rw [List.count_reverse, maskOf_indices_count]

theorem count_le_iff_decode_card {m : ℕ} (bits : List Bool) (hlen : bits.length = m)
    (limit : ℕ) :
    bits.count true ≤ limit ↔ (decode m bits).card ≤ limit := by
  rw [decode_card_count bits hlen]

theorem reverse_count_le_iff_decode_card {m : ℕ} (bits : List Bool)
    (hlen : bits.length = m) (limit : ℕ) :
    bits.reverse.count true ≤ limit ↔ (decode m bits).card ≤ limit := by
  rw [List.count_reverse, decode_card_count bits hlen]

/-- The filter's strict threshold `limit + 1` implements the cover-size
test `card ≤ limit`, with the exact orientation of emitted records. -/
theorem reverse_count_lt_succ_iff_decode_card {m : ℕ} (bits : List Bool)
    (hlen : bits.length = m) (limit : ℕ) :
    bits.reverse.count true < limit + 1 ↔ (decode m bits).card ≤ limit := by
  rw [List.count_reverse, decode_card_count bits hlen]
  omega

end Sudoku.FinMaskCardinality
