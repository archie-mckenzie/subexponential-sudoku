import Sudoku.RecoveryProgramSemantics
import Sudoku.SmallCoverDPFamilySemantics
import Sudoku.SmallCoverCanonical
import Mathlib.Data.List.FinRange

/-!
# Fixed-index masks for the finite candidate family

The bit at position `i` always refers to candidate `i : Fin m`. These
conversions do not filter or renumber the original candidate record list.
The final selection theorem identifies the family loop's actual list with
the restriction of this decoded finite family to the queried target.
-/

namespace Sudoku.FinMaskSelection

/-- Forget the proof that each permanent candidate index is bounded. -/
def indices {m : ℕ} (s : Finset (Fin m)) : Finset ℕ := s.image Fin.val

/-- Interpret bounded natural indices in the original finite candidate type. -/
def ofIndices (m : ℕ) (s : Finset ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i.val ∈ s)

/-- The set of candidates whose fixed-position membership bits are true. -/
def decode (m : ℕ) (bits : List Bool) : Finset (Fin m) :=
  ofIndices m (RecoveryProgramMask.selected bits)

@[simp] theorem mem_ofIndices {m : ℕ} {s : Finset ℕ} {i : Fin m} :
    i ∈ ofIndices m s ↔ i.val ∈ s := by simp [ofIndices]

@[simp] theorem mem_decode {m : ℕ} {bits : List Bool} {i : Fin m} :
    i ∈ decode m bits ↔ i.val ∈ RecoveryProgramMask.selected bits :=
  mem_ofIndices

theorem indices_bound {m : ℕ} (s : Finset (Fin m)) :
    ∀ i ∈ indices s, i < m := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
  exact j.isLt

theorem indices_ofIndices (m : ℕ) (s : Finset ℕ)
    (hbound : ∀ i ∈ s, i < m) : indices (ofIndices m s) = s := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact mem_ofIndices.mp hj
  · intro hi
    exact Finset.mem_image.mpr ⟨⟨i, hbound i hi⟩, mem_ofIndices.mpr hi, rfl⟩

@[simp] theorem ofIndices_indices {m : ℕ} (s : Finset (Fin m)) :
    ofIndices m (indices s) = s := by
  ext i
  rw [mem_ofIndices]
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
    exact Fin.val_injective hji ▸ hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem indices_ofIndices_of_subset_range {m : ℕ} (s : Finset ℕ)
    (hbound : s ⊆ Finset.range m) : indices (ofIndices m s) = s :=
  indices_ofIndices m s (fun i hi => Finset.mem_range.mp (hbound hi))

/-- The two fixed-index representations preserve witness containment. -/
theorem indices_subset_iff {m : ℕ} (s : Finset (Fin m)) (t : Finset ℕ) :
    indices s ⊆ t ↔ s ⊆ ofIndices m t := by
  constructor
  · intro h i hi
    exact mem_ofIndices.mpr (h (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  · intro h i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact mem_ofIndices.mp (h hj)

theorem ofIndices_subset_iff {m : ℕ} (s : Finset ℕ) (t : Finset (Fin m))
    (hbound : ∀ i ∈ s, i < m) :
    ofIndices m s ⊆ t ↔ s ⊆ indices t := by
  constructor
  · intro h i hi
    exact Finset.mem_image.mpr
      ⟨⟨i, hbound i hi⟩, h (mem_ofIndices.mpr hi), rfl⟩
  · intro h i hi
    have hval := h (mem_ofIndices.mp hi)
    rcases Finset.mem_image.mp hval with ⟨j, hj, hji⟩
    exact Fin.val_injective hji ▸ hj

theorem indices_decode {m : ℕ} (bits : List Bool) (hlen : bits.length = m) :
    indices (decode m bits) = RecoveryProgramMask.selected bits := by
  apply indices_ofIndices
  intro i hi
  simpa only [hlen] using RecoveryProgramMask.mem_selected_lt_length hi

theorem decode_maskOf (m : ℕ) (chosen : Finset ℕ)
    (hbound : ∀ i ∈ chosen, i < m) :
    decode m (RecoveryProgramMask.maskOf m chosen) = ofIndices m chosen := by
  unfold decode
  rw [RecoveryProgramMask.selected_maskOf m chosen hbound]

@[simp] theorem decode_maskOf_indices {m : ℕ} (chosen : Finset (Fin m)) :
    decode m (RecoveryProgramMask.maskOf m (indices chosen)) = chosen := by
  rw [decode_maskOf m (indices chosen) (indices_bound chosen), ofIndices_indices]

theorem maskOf_indices_decode {m : ℕ} (bits : List Bool) (hlen : bits.length = m) :
    RecoveryProgramMask.maskOf m (indices (decode m bits)) = bits := by
  rw [indices_decode bits hlen]
  simpa only [hlen] using RecoveryProgramMask.maskOf_selected bits

theorem decode_injective_of_length {m : ℕ} {left right : List Bool}
    (hl : left.length = m) (hr : right.length = m)
    (heq : decode m left = decode m right) : left = right := by
  apply RecoveryProgramMask.selected_injective_of_length (hl.trans hr.symm)
  have h := congrArg indices heq
  simpa only [indices_decode left hl, indices_decode right hr] using h

theorem indices_mono {m : ℕ} {left right : Finset (Fin m)} (h : left ⊆ right) :
    indices left ⊆ indices right := Finset.image_subset_image h

theorem ofIndices_mono {m : ℕ} {left right : Finset ℕ} (h : left ⊆ right) :
    ofIndices m left ⊆ ofIndices m right := by
  intro i hi
  exact mem_ofIndices.mpr (h (mem_ofIndices.mp hi))

theorem decode_mono_selected {m : ℕ} {left right : List Bool}
    (h : RecoveryProgramMask.selected left ⊆ RecoveryProgramMask.selected right) :
    decode m left ⊆ decode m right := ofIndices_mono h

theorem decode_submask {m : ℕ} {left right : List Bool}
    (h : RecoveryProgramSemantics.Submask left right) :
    decode m left ⊆ decode m right := decode_mono_selected h.selected_subset

@[simp] theorem indices_card {m : ℕ} (s : Finset (Fin m)) :
    (indices s).card = s.card := Finset.card_image_of_injective s Fin.val_injective

theorem card_indices {m : ℕ} (s : Finset (Fin m)) :
    (indices s).card = s.card := indices_card s

theorem decode_card {m : ℕ} (bits : List Bool) (hlen : bits.length = m) :
    (decode m bits).card = (RecoveryProgramMask.selected bits).card := by
  rw [← indices_card (decode m bits), indices_decode bits hlen]

theorem decode_card_le (m : ℕ) (bits : List Bool) : (decode m bits).card ≤ m := by
  simpa only [Fintype.card_fin] using Finset.card_le_univ (decode m bits)

/-- The family loop selects precisely the true entries of the zipped input
whose edges are contained in the current target. -/
theorem mem_selected_iff_zip {E : Type*} [DecidableEq E] {N : ℕ}
    (target : Finset (Fin N)) (edge : E → Finset (Fin N))
    (family : List E) (bits : List Bool) (e : E) :
    e ∈ SmallCoverDPFamilySemantics.selected target edge family bits ↔
      (e, true) ∈ family.zip bits ∧ edge e ⊆ target := by
  induction family generalizing bits with
  | nil => simp [SmallCoverDPFamilySemantics.selected]
  | cons first rest ih =>
      cases bits with
      | nil => simp [SmallCoverDPFamilySemantics.selected]
      | cons bit bits =>
          by_cases he : e = first
          · subst e
            cases bit <;> by_cases hf : edge first ⊆ target <;>
              simp [SmallCoverDPFamilySemantics.selected, hf, ih]
          · cases bit <;> by_cases hf : edge first ⊆ target <;>
              simp [SmallCoverDPFamilySemantics.selected, hf, ih, he, Ne.symm he]

theorem mem_zip_finRange_true {m : ℕ} (bits : List Bool) (hlen : bits.length = m)
    (i : Fin m) :
    (i, true) ∈ (List.finRange m).zip bits ↔
      i.val ∈ RecoveryProgramMask.selected bits := by
  constructor
  · intro hi
    rcases List.mem_iff_getElem.mp hi with ⟨j, hj, hpair⟩
    have hjbits : j < bits.length := List.lt_length_right_of_zip hj
    have hval : j = i.val := by
      have h := congrArg (fun pair : Fin m × Bool => pair.1.val) hpair
      simpa only [List.getElem_zip, List.getElem_finRange, Fin.val_cast] using h
    have hbit : bits[j] = true := by
      have h := congrArg (fun pair : Fin m × Bool => pair.2) hpair
      simpa only [List.getElem_zip] using h
    subst j
    exact (RecoveryProgramMask.mem_selected_at bits i.val hjbits).mpr hbit
  · intro hi
    have hibits : i.val < bits.length := by simpa only [hlen] using i.isLt
    have hbit := (RecoveryProgramMask.mem_selected_at bits i.val hibits).mp hi
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by simpa only [List.length_zip, List.length_finRange, hlen,
      Nat.min_self] using i.isLt, ?_⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [List.getElem_zip, List.getElem_finRange, Fin.val_cast]
    · simpa only [List.getElem_zip] using hbit

/-- The actual fixed-order family-loop selection equals the semantic
available candidate family restricted to the queried target. -/
theorem selected_toFinset {m N : ℕ} (target : Finset (Fin N))
    (edge : Fin m → Finset (Fin N)) (bits : List Bool) (hlen : bits.length = m) :
    (SmallCoverDPFamilySemantics.selected target edge (List.finRange m) bits).toFinset =
      (decode m bits).filter (fun e => edge e ⊆ target) := by
  ext i
  simp only [List.mem_toFinset, mem_selected_iff_zip,
    mem_zip_finRange_true bits hlen i, Finset.mem_filter, mem_decode]

theorem selected_eq_restricted {m N : ℕ} (target : Finset (Fin N))
    (edge : Fin m → Finset (Fin N)) (bits : List Bool) (hlen : bits.length = m) :
    (SmallCoverDPFamilySemantics.selected target edge (List.finRange m) bits).toFinset =
      SmallCoverCanonical.restricted (decode m bits) edge target :=
  selected_toFinset target edge bits hlen

theorem selected_nodup {m N : ℕ} (target : Finset (Fin N))
    (edge : Fin m → Finset (Fin N)) (bits : List Bool) :
    (SmallCoverDPFamilySemantics.selected target edge (List.finRange m) bits).Nodup :=
  (List.nodup_finRange m).sublist
    (SmallCoverDPFamilySemantics.selected_sublist target edge (List.finRange m) bits)

theorem selected_reverse_nodup {m N : ℕ} (target : Finset (Fin N))
    (edge : Fin m → Finset (Fin N)) (bits : List Bool) :
    (SmallCoverDPFamilySemantics.selected target edge (List.finRange m) bits).reverse.Nodup :=
  List.nodup_reverse.mpr (selected_nodup target edge bits)

end Sudoku.FinMaskSelection
