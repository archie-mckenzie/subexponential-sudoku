import Sudoku.GreedyAllFingerprintsPolynomial
import Sudoku.Offset.SimplexSweepGreedyMap
import Mathlib

/-! The complete all-fingerprint machine with explicit register and stack
initialization. Input rows are distinct characteristic vectors. The output
may contain repeated masks, with a bound on the actual record count. -/

namespace Sudoku.Frontier.SimplexSweepGreedy

open OAI.Algorithms.SubexponentialSAT BitProgram
open GreedyAllFingerprintsProgram GreedyAllFingerprintsCorrectness
open GreedyAllFingerprintsExecution

noncomputable section
variable {m : ℕ}

private opaque rawCoefficient : { n : ℕ // n = GreedyAllFingerprintsPolynomial.primitiveCoefficient } :=
  ⟨GreedyAllFingerprintsPolynomial.primitiveCoefficient, rfl⟩

def coefficient : ℕ := (rawCoefficient.val + 1) * 130^12

private theorem positive (n : ℕ) : 0 < (n+1)*130^12 :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))

theorem coefficient_pos : 0 < coefficient :=
  positive rawCoefficient.val

def cap (m t : ℕ) : ℕ := coefficient * ((m+1)*(t+1))^12

/-- Each of the 64 stacks initially uses at most twice this product,
including the record delimiters and the unary threshold. -/
def coreAllowance (m t : ℕ) : ℕ := 128 * ((m+1)*(t+1))

def input (ground : Finset (Fin m)) (rows : List (Finset (Fin m)))
    (ell d : ℕ) : GreedyRoundProgram.Data :=
  ⟨fun _ => false,fun j =>
    if j = GreedyRoundProgram.Port.ground then GreedyActiveProgram.mask ground
    else if j = GreedyRoundProgram.Port.family then GreedyRoundProgram.familyWire rows
    else if j = GreedyRoundProgram.Port.threshold then Subexp.UnaryCompare.encode (ell*d)
    else if j = Native.Port.width then List.replicate m false
    else if j = Native.Port.ell then List.replicate ell true
    else []⟩

theorem input_bits (ground : Finset (Fin m)) (rows : List (Finset (Fin m)))
    (ell d : ℕ) (hp : 0 < ell) (hm : ell ≤ m) (hr : rows.length ≤ d^ell) :
    stackBits (input ground rows ell d).stacks ≤ coreAllowance m (d^ell) := by
  have hd : d ≤ d^ell := Nat.le_self_pow hp.ne' _
  have prod := Nat.mul_le_mul hm hd
  have recs := Nat.mul_le_mul_left (2*m+2) hr
  calc
    _ ≤ ∑ _ : Fin 64, 2*((m+1)*(d^ell+1)) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [input]
      split_ifs <;> simp only [GreedyActiveProgram.mask_length,
        GreedyRoundInvariant.familyWire_length, Subexp.UnaryCompare.encode_length,
        List.length_replicate, List.length_nil] <;> nlinarith
    _ = _ := by simp [coreAllowance]; ring

theorem ready (ground : Finset (Fin m)) (rows : List (Finset (Fin m)))
    (ell d : ℕ) (hp : 0 < ell) (hm : ell ≤ m) (hr : rows.length ≤ d^ell) :
    Ready ground rows ell d (coreAllowance m (d^ell)) (input ground rows ell d) := by
  refine ⟨rfl, rfl, rfl, rfl, List.length_replicate, rfl, ?_, ?_⟩
  · intro j hj
    have static : ∀ j ∈ Native.completedScratch, j ≠ GreedyRoundProgram.Port.ground ∧
        j ≠ GreedyRoundProgram.Port.family ∧ j ≠ GreedyRoundProgram.Port.threshold ∧
        j ≠ Native.Port.width ∧ j ≠ Native.Port.ell := by decide
    obtain ⟨a,b,c,f,g⟩ := static j hj
    simp [input,a,b,c,f,g]
  · have a := GreedyFingerprintStorage.decomposition (input ground rows ell d)
    have b := input_bits ground rows ell d hp hm hr
    omega

private theorem fits_aux (coeff m r ell d : ℕ) (hp : 0 < ell) (hm : ell ≤ m) (hr : r ≤ d^ell) :
    coeff *
      (coreAllowance m (d^ell) + m + r + ell + ell*d + 1)^12 ≤
      ((coeff+1) * 130^12) * ((m+1)*(d^ell+1))^12 := by
  have hd : d ≤ d^ell := Nat.le_self_pow hp.ne' _
  have prod := Nat.mul_le_mul hm hd
  have budget : coreAllowance m (d^ell) + m + r + ell + ell*d + 1 ≤
      130 * ((m+1)*(d^ell+1)) := by
    unfold coreAllowance
    nlinarith
  have hw := Nat.pow_le_pow_left budget 12
  rw [mul_pow] at hw
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _) hw

/-- This execution scans the complete fingerprint table and emits every
selected record. The initial data include precisely the two input masks,
the complete table, and the numeric parameters on their designated ports. -/
theorem primitive_rows (ground : Finset (Fin m)) (rows : List (Finset (Fin m)))
    (ell d : ℕ) (hp : 0 < ell) (hm : ell ≤ m) (hr : rows.length ≤ d^ell)
    (hn : rows.Nodup) (hs : ∀ row ∈ rows, row.card ≤ ell) :
    ∃ (b : GreedyRoundProgram.Data) (records : List (List Bool)),
      records.length ≤ rows.length ∧
      b.stacks Native.Port.output = Encoding.encodeList id records ∧
      (records.map (decode (m := m))).toFinset =
        GreedyContainers.containers ground rows.toFinset ell d ∧
      Computation.RunsIn (primitive Native.program).step (cap m (d^ell))
        (primitiveCfg Native.program ((input ground rows ell d).withPC (some Native.program.entry)))
        (primitiveCfg Native.program (b.withPC none)) := by
  obtain ⟨b,_,_,hout,he⟩ := GreedyAllFingerprintsPolynomial.primitive_execution
    ground rows hn ell d _ hs _ (ready ground rows ell d hp hm hr) rfl rfl
  rw [← rawCoefficient.property] at he
  exact ⟨b,outputRecords ground rows ell d,outputRecords_length_le ..,hout,
    outputRecords_toFinset ..,he.mono (fits_aux rawCoefficient.val m rows.length ell d hp hm hr)⟩

variable {E : Type*} [LinearOrder E]

def indexedInput (e : E ≃o Fin m) (ground : Finset E) (rows : Finset (Finset E))
    (ell d : ℕ) : GreedyRoundProgram.Data :=
  input (ground.image e) (liftRows e rows).toList ell d

theorem primitive_containers (e : E ≃o Fin m) (ground : Finset E) (rows : Finset (Finset E))
    (ell d : ℕ) (hp : 0 < ell) (hm : ell ≤ m) (hr : rows.card ≤ d^ell)
    (hs : ∀ row ∈ rows, row.card ≤ ell) :
    ∃ (b : GreedyRoundProgram.Data) (records : List (List Bool)),
      records.length ≤ rows.card ∧
      b.stacks Native.Port.output = Encoding.encodeList id records ∧
      liftRows e.symm (records.map (decode (m := m))).toFinset =
        GreedyContainers.containers ground rows ell d ∧
      Computation.RunsIn (primitive Native.program).step (cap m (d^ell))
        (primitiveCfg Native.program ((indexedInput e ground rows ell d).withPC (some Native.program.entry)))
        (primitiveCfg Native.program (b.withPC none)) := by
  have hl : (liftRows e rows).toList.length = rows.card := by
    rw [Finset.length_toList, liftRows_card]
  have hh : ∀ row ∈ (liftRows e rows).toList, row.card ≤ ell := by
    intro row hx
    rw [Finset.mem_toList] at hx
    obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.card_image_le.trans (hs s h)
  obtain ⟨b, recs, hc, hb, hout, he⟩ := primitive_rows (ground.image e) (liftRows e rows).toList
    ell d hp hm (hl.le.trans hr) (Finset.nodup_toList _) hh
  refine ⟨b, recs, hc.trans hl.le, hb, ?_, he⟩
  rw [hout, Finset.toList_toFinset, containers_map, liftRows_symm]

end
end Sudoku.Frontier.SimplexSweepGreedy
