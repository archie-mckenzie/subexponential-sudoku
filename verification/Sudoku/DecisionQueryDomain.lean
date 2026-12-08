import Mathlib.Data.Fintype.Vector
import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

/-!
# Finite query domains with noncanonical binary headers

The board frontend need only produce a bounded-length binary word for the
requirement count. All such words and every fixed-length membership mask
belong to this finite domain; no canonical binary representation is assumed.
-/

namespace Sudoku.DecisionQueryDomain

open OAI.Algorithms.SubexponentialSAT

abbrev BoundedWord (bound : ℕ) := Σ n : Fin (bound + 1), List.Vector Bool n.val

def word {bound : ℕ} (w : BoundedWord bound) : List Bool := w.2.toList

theorem word_length_le {bound : ℕ} (w : BoundedWord bound) : (word w).length ≤ bound := by
  have h := w.1.isLt
  simpa only [word, List.Vector.toList_length] using (show w.1.val ≤ bound by omega)

def boundedWord (bound : ℕ) (w : List Bool) (hlen : w.length ≤ bound) : BoundedWord bound :=
  ⟨⟨w.length, by omega⟩, ⟨w, rfl⟩⟩

@[simp] theorem word_boundedWord (bound : ℕ) (w : List Bool) (hlen : w.length ≤ bound) :
    word (boundedWord bound w hlen) = w := rfl

abbrev Header (b : ℕ) :=
  {w : BoundedWord (4 * b ^ 4 + 1) // BinaryArithmetic.toNat (word w) = 4 * b ^ 4}

/-- This finite family includes every header and query mask permitted by
the physical board frontend and recovery controller. -/
abbrev Query (b : ℕ) := Header b × List.Vector Bool (b ^ 6)

def header {b : ℕ} (q : Query b) : List Bool := word q.1.val
def mask {b : ℕ} (q : Query b) : List Bool := q.2.toList

theorem header_value {b : ℕ} (q : Query b) :
    BinaryArithmetic.toNat (header q) = 4 * b ^ 4 := q.1.property

theorem header_length {b : ℕ} (q : Query b) :
    (header q).length ≤ 4 * b ^ 4 + 1 := word_length_le q.1.val

theorem mask_length {b : ℕ} (q : Query b) : (mask q).length = b ^ 6 :=
  q.2.property

def ofWords (b : ℕ) (nb retained : List Bool)
    (hvalue : BinaryArithmetic.toNat nb = 4 * b ^ 4)
    (hheader : nb.length ≤ 4 * b ^ 4 + 1) (hmask : retained.length = b ^ 6) : Query b :=
  ⟨⟨boundedWord _ nb hheader, hvalue⟩, ⟨retained, hmask⟩⟩

@[simp] theorem header_ofWords (b : ℕ) (nb retained : List Bool)
    (hvalue : BinaryArithmetic.toNat nb = 4 * b ^ 4)
    (hheader : nb.length ≤ 4 * b ^ 4 + 1) (hmask : retained.length = b ^ 6) :
    header (ofWords b nb retained hvalue hheader hmask) = nb := rfl

@[simp] theorem mask_ofWords (b : ℕ) (nb retained : List Bool)
    (hvalue : BinaryArithmetic.toNat nb = 4 * b ^ 4)
    (hheader : nb.length ≤ 4 * b ^ 4 + 1) (hmask : retained.length = b ^ 6) :
    mask (ofWords b nb retained hvalue hheader hmask) = retained := rfl

theorem forall_queries_iff (b : ℕ) (P : List Bool → List Bool → Prop) :
    (∀ q : Query b, P (header q) (mask q)) ↔
      ∀ nb retained, BinaryArithmetic.toNat nb = 4 * b ^ 4 →
        nb.length ≤ 4 * b ^ 4 + 1 → retained.length = b ^ 6 → P nb retained := by
  constructor
  · intro h nb retained hv hn hm
    exact h (ofWords b nb retained hv hn hm)
  · intro h q
    exact h (header q) (mask q) (header_value q) (header_length q) (mask_length q)

/-- The finite-instance argument used by the exceptional-prefix maximum. -/
noncomputable def queryFintype (b : ℕ) : Fintype (Query b) := by
  classical
  infer_instance

end Sudoku.DecisionQueryDomain
