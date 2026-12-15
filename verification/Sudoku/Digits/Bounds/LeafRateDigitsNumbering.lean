import Sudoku.Digits.Encoding.EncodingSize
import Sudoku.Basic

/-! Number the leaf's variables consecutively by counting predecessors in
the computable natural-number encoding of their coordinates. -/

namespace Sudoku.Frontier.LeafRateDigitsNumbering

open EncodingSize

variable {b : ℕ} (k : ℕ) (rad : Cell b → ℕ)

private def before (v : DigitVar k rad) : Finset (DigitVar k rad) :=
  Finset.univ.filter fun w => Encodable.encode w < Encodable.encode v

/-- The output field is an index, including for leaves with nonuniform radices. -/
def index (v : DigitVar k rad) : Fin (Fintype.card (DigitVar k rad)) :=
  ⟨(before k rad v).card, by
    change (before k rad v).card < (Finset.univ : Finset (DigitVar k rad)).card
    apply Finset.card_lt_card
    exact Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ _, lt_irrefl _⟩⟩

private theorem index_lt {u v : DigitVar k rad}
    (h : Encodable.encode u < Encodable.encode v) : index k rad u < index k rad v := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (show before k rad u ⊆ before k rad v by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans h⟩)).mpr
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
    fun hu => lt_irrefl _ (Finset.mem_filter.mp hu).2⟩

theorem index_injective : Function.Injective (index k rad) := by
  intro u v he
  rcases lt_trichotomy (Encodable.encode u) (Encodable.encode v) with h | h | h
  · exact False.elim ((index_lt k rad h).ne he)
  · exact Encodable.encode_injective h
  · exact False.elim ((index_lt k rad h).ne he.symm)

theorem index_bijective : Function.Bijective (index k rad) :=
  (Fintype.bijective_iff_injective_and_card (index k rad)).mpr
    ⟨index_injective k rad, by simp⟩

end Sudoku.Frontier.LeafRateDigitsNumbering
