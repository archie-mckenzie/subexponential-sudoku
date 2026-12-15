import Mathlib

/-!
Offset-coded routing on the word and monomial pairs. The rectangular
payload acts on packet tags alone. The marker decomposes into an external
row exponent and one packet-to-tag exponent, both nonnegative.
-/
namespace Sudoku.Frontier.SimplexOffset

open Finset Polynomial
open scoped Classical
noncomputable section

/-- A word and a monomial together have a code in [0,K). An ordinary
packet records a displacement, an offset and a bucket index. A padding
packet has no offset and emits exactly one tag. -/
structure Buckets (I R G P Q : Type) (K : ℕ) where
  code : G ↪ Fin K
  j : Q → Fin K
  coord : I → G
  tag : I → Q
  col_inj : ∀ l l', coord l = coord l' → tag l = tag l' → l = l'
  tgt : R → I
  packet : R → P
  off : P → Option ℕ
  encoded : ∀ r o, off (packet r) = some o →
    (code (coord (tgt r))).val + o = (j (tag (tgt r))).val + K
  separated : ∀ r r', packet r = packet r' →
    (off (packet r) = none ∨ j (tag (tgt r)) = j (tag (tgt r'))) →
    tag (tgt r) = tag (tgt r')

/-- The coefficient selected per target column. -/
def phase (K g j : ℕ) : ℕ := 2 * g * (j + K)

/-- For genuine requests the offset determines the desired output. -/
def external (K g j : ℕ) (off : Option ℕ) : ℕ :=
  match off with
  | some o => g^2 + 2*g*o
  | none => phase K g j

def shift (K j : ℕ) (off : Option ℕ) : ℕ :=
  match off with
  | some o => ((j + K : ℕ) - o)^2 + (o - (j + K))^2
  | none => 0

/-- The two natural subtractions together implement the square of the
signed difference even at a prospective hit with the wrong tag. -/
theorem offset_identity (K g j j' o : ℕ) :
    external K g j (some o) + shift K j' (some o) =
      phase K g j' + ((g + o) - (j' + K))^2 + ((j' + K) - (g + o))^2 := by
  simp only [external, shift, phase]
  rcases le_total (j' + K) o with h | h
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (by omega : j' + K ≤ j' + K + a),
      Nat.add_sub_cancel_left, show g + (j' + K + a) - (j' + K) = g + a by omega,
      Nat.sub_eq_zero_of_le (by omega : j' + K ≤ g + (j' + K + a))]
    ring
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
  rw [ha, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (by omega : o ≤ o + a),
    show g + o - (o + a) = g - a by omega, show o + a - (g + o) = a - g by omega]
  rcases le_total g a with h | h
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (by omega : g ≤ g + b)]
    ring
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (by omega : a ≤ a + b)]
    ring

theorem offset_exact {K g j o : ℕ} (h : g + o = j + K) :
    external K g j (some o) + shift K j (some o) = phase K g j := by
  simp [offset_identity, h]

theorem offset_strict {K g j o : ℕ} (h : g + o = j + K)
    {j' : ℕ} (hne : j ≠ j') :
    phase K g j' < external K g j (some o) + shift K j' (some o) := by
  rw [offset_identity, h]
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact lt_add_of_le_of_pos (Nat.le_add_right _ _) (pow_pos (by omega) _)
  · exact lt_of_lt_of_le (lt_add_of_pos_right _ (pow_pos (by omega) _)) (Nat.le_add_right _ _)

namespace Buckets

variable {I R G P Q : Type} {K : ℕ}
    (d : Buckets I R G P Q K)

/-- The tag relation is the image of the requests. -/
def hit (p : P) (q : Q) : Prop :=
  ∃ r, d.packet r = p ∧ d.tag (d.tgt r) = q

def rowDegree (r : R) : ℕ :=
  external K (d.code (d.coord (d.tgt r))).val (d.j (d.tag (d.tgt r))).val (d.off (d.packet r))

def payloadDegree (p : P) (q : Q) : ℕ :=
  shift K (d.j q).val (d.off p)

def targetDegree (l : I) : ℕ :=
  phase K (d.code (d.coord l)).val (d.j (d.tag l)).val

theorem requested (r : R) :
    d.hit (d.packet r) (d.tag (d.tgt r)) ∧
    d.rowDegree r + d.payloadDegree (d.packet r) (d.tag (d.tgt r)) =
      d.targetDegree (d.tgt r) := by
  refine ⟨⟨r,rfl,rfl⟩,?_⟩
  unfold rowDegree payloadDegree targetDegree
  cases ho : d.off (d.packet r) with
  | none => simp [external,shift]
  | some o => exact offset_exact (d.encoded r o ho)

theorem strict (r : R) (l : I) (hc : d.coord l = d.coord (d.tgt r))
    (hh : d.hit (d.packet r) (d.tag l)) (hne : l ≠ d.tgt r) :
    d.targetDegree l < d.rowDegree r + d.payloadDegree (d.packet r) (d.tag l) := by
  obtain ⟨r',hp,hq⟩ := hh
  have ne : ¬(d.off (d.packet r) = none ∨
      d.j (d.tag (d.tgt r)) = d.j (d.tag (d.tgt r'))) := by
    intro h
    exact hne (d.col_inj _ _ hc (hq.symm.trans (d.separated _ _ hp.symm h).symm))
  unfold targetDegree rowDegree payloadDegree
  rw [hc]
  cases ho : d.off (d.packet r) with
  | none => exact False.elim (ne (Or.inl ho))
  | some o =>
    apply offset_strict (d.encoded r o ho)
    exact fun h => ne (Or.inr ((Fin.ext h).trans (congrArg d.j hq.symm)))

/-- One rectangular polynomial matrix, independent of word or monomial.
Its Kronecker product with the identity is used before the inverse
auxiliary change of basis. -/
def payload : Matrix P Q ℚ[X] :=
  Matrix.of fun p q => if d.hit p q then X ^ d.payloadDegree p q else 0

def lift : Matrix (G × P) I ℚ[X] :=
  Matrix.of fun l i => if l.1 = d.coord i then d.payload l.2 (d.tag i) else 0

def rows (a : R → G → ℚ) : Matrix R (G × P) ℚ[X] :=
  Matrix.of fun r l => if l.2 = d.packet r then monomial (d.rowDegree r) (a r l.1) else 0

def entry (a : R → G → ℚ) (r : R) (l : I) : ℚ[X] :=
  if d.hit (d.packet r) (d.tag l)
  then monomial (d.rowDegree r + d.payloadDegree (d.packet r) (d.tag l)) (a r (d.coord l))
  else 0

theorem factor [Fintype G] [Fintype P] (a : R → G → ℚ) (r : R) (l : I) :
    (d.rows a * d.lift) r l = d.entry a r l := by
  rw [Matrix.mul_apply, sum_eq_single (d.coord l,d.packet r)]
  · simp only [rows,lift,payload,entry,Matrix.of_apply, ite_true]
    split
    · rw [← monomial_one_right_eq_X_pow, monomial_mul_monomial,mul_one]
    · exact mul_zero _
  · intro y _ hy
    by_cases hp : y.2 = d.packet r
    · have hc : y.1 ≠ d.coord l := fun h => hy (Prod.ext h hp)
      simp [lift,hc]
    · simp [rows,hp]
  · simp

end Buckets
end
end Sudoku.Frontier.SimplexOffset
