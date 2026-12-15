import Sudoku.Digits.Wire.ClausesGuard
import Sudoku.SerializationWire

/-! Canonical CNF assembly from bounded integer keys with set membership. -/
namespace Sudoku.Frontier.DigitWireClauses

open OAI.Algorithms.SubexponentialSAT
open DigitWireClausesGuard DigitWireClausesOrder SerializationWire

theorem flatRecords (ks : List ℕ) (keep : ℕ → Bool) (read : ℕ → List ℕ) :
    ks.flatMap (fun q => if keep q then true :: clauseFragment (read q) else []) ++ [false]
      = bodyFragment ((ks.filter keep).map read) := by
  induction ks with
  | nil => simp
  | cons q qs ih =>
    cases h : keep q <;> simp [h, ih, List.append_assoc]

theorem selected_correct {n : ℕ} (w : ℕ) (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost w F) (raw : ℕ → Bool)
    (hraw : ∀ q < (2*n+1)^w, ∀ _ : validAfter (2*n+1) w q 0 = true,
      raw q = true ↔ ∃ C ∈ F, (Encoding.clauseNumbers C).toFinset =
        (decode (2*n+1) w q).toFinset) :
    (((List.range ((2*n+1)^w)).filter (fun q => validAfter (2*n+1) w q 0 && raw q)).map
      (decode (2*n+1) w)) = Encoding.cnfNumbers F := by
  apply enum_eq_cnfNumbers w F hw
  intro q hq
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hg, hm⟩
    obtain ⟨C, hC, hs⟩ := (hraw q hq hg).mp hm
    obtain ⟨hr, hp, _⟩ := sound hg
    have he : Encoding.clauseNumbers C = decode (2*n+1) w q := by
      apply ((C.image Encoding.literalCode).sortedLT_sort.pairwise).eq_of_mem_iff hp
      intro i
      simpa only [List.mem_toFinset, Encoding.clauseNumbers] using Finset.ext_iff.mp hs i
    exact ⟨C,hC,he ▸ hr⟩
  · rintro ⟨C, hC, rfl⟩
    have hl : (Encoding.clauseNumbers C).length ≤ w := by simpa using hw C hC
    have hb : ∀ x ∈ Encoding.clauseNumbers C, x+1 < 2*n+1 := by
      intro x hx
      have := Encoding.mem_clauseNumbers_lt hx
      omega
    have hg := valid_key (by omega : 0 < 2*n+1) w (Encoding.clauseNumbers C) 0 hl hb
      (C.image Encoding.literalCode).sortedLT_sort.pairwise (by intros; omega)
    refine ⟨hg,(hraw _ hq hg).mpr ⟨C,hC,?_⟩⟩
    rw [decode_key (by omega) w _ hl hb]

end Sudoku.Frontier.DigitWireClauses
