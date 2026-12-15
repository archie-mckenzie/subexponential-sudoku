import Sudoku.Offset.SimplexOffsetPacking
import Sudoku.Offset.SimplexOffsetPayload

/-!
# From owner packets to a rectangular offset layout

All requests carry their own input word, including requests assigned to
padding columns. The first coordinate of each packet gives the common
displacement of its requests.
-/

namespace Sudoku.Frontier.SimplexOffsetLayout

open Finset SimplexOffset SimplexOffsetPacking
noncomputable section

variable {T X G : Type} {K B H : ℕ}

section Packed

variable (owners : T → Finset X) (f : T ↪ (G × Fin K) × Fin B)
    (code : G ↪ Fin K) (packet : Request owners → Packet X K H)
    (offsetFormula : ∀ r, (packet r).2.1.val = (f r.1).1.2.val + K - (code (f r.1).1.1).val)
    (packetInj : ∀ r r', packet r = packet r' → (f r.1).1.2 = (f r'.1).1.2 → r = r')

/-- Form a payload layout directly from the offset and separation properties. -/
def packed : Buckets ((G × Fin K) × Fin B) (Request owners) G (Packet X K H) (Fin K × Fin B) K where
  code := code
  j := Prod.fst
  coord := fun i => i.1.1
  tag := fun i => (i.1.2, i.2)
  col_inj := by
    intro i i' hg ht
    rcases Prod.mk.inj ht with ⟨hj, hb⟩
    exact Prod.ext (Prod.ext hg hj) hb
  tgt := fun r => f r.1
  packet := packet
  off := fun p => some p.2.1.val
  encoded := by
    intro r o he
    change (code (f r.1).1.1).val + o = (f r.1).1.2.val + K
    rw [← Option.some.inj he, offsetFormula]
    omega
  separated := by
    intro r r' hp hs
    have hq := packetInj r r' hp (hs.resolve_left (by simp))
    rw [hq]

local notation "D" => packed owners f code packet offsetFormula packetInj

@[simp] theorem packed_code : (D).code = code := rfl
@[simp] theorem packed_j (q : Fin K × Fin B) : (D).j q = q.1 := rfl
@[simp] theorem packed_coord (i : (G × Fin K) × Fin B) : (D).coord i = i.1.1 := rfl
@[simp] theorem packed_tag (i : (G × Fin K) × Fin B) : (D).tag i = (i.1.2, i.2) := rfl
@[simp] theorem packed_tgt (r : Request owners) : (D).tgt r = f r.1 := rfl
@[simp] theorem packed_packet : (D).packet = packet := rfl
@[simp] theorem packed_off (p : Packet X K H) : (D).off p = some p.2.1.val := rfl

/-- The input of a request is its owner, and the corresponding packet displacement
compares this owner with the word of the target. -/
theorem displacement_eq (xor : X → X → X) (word : G → X)
    (hx : ∀ r, (packet r).1 = xor r.2.val (word (f r.1).1.1)) (r : Request owners) :
    ((D).packet r).1 = xor r.2.val (word ((D).coord ((D).tgt r))) :=
  hx r

end Packed

/-- Balance all targets and retain the complete bucket data and word formula
at the chosen embedding. -/
theorem balanced [Fintype T] [Fintype G] [DecidableEq X] [DecidableEq G]
    {d m : ℕ} (owners : T → Finset X)
    (few : ∀ t, (owners t).card ≤ d)
    (mass : ∀ x, (univ.filter fun t => x ∈ owners t).card ≤ m)
    (room : 2 * Fintype.card T ≤ Fintype.card (G × Fin K) * B)
    (cap : 4 * d * m ≤ Fintype.card (G × Fin K) * H) (pos : 0 < H)
    (code : G ↪ Fin K) (xor : X → X → X) (word : G → X)
    (xor_left : ∀ w x x', xor x w = xor x' w → x = x') :
    ∃ (f : T ↪ (G × Fin K) × Fin B) (packet : Request owners → Packet X K H)
      (offsetFormula : ∀ r, (packet r).2.1.val = (f r.1).1.2.val + K - (code (f r.1).1.1).val)
      (packetInj : ∀ r r', packet r = packet r' → (f r.1).1.2 = (f r'.1).1.2 → r = r'),
      let D := packed owners f code packet offsetFormula packetInj
      ∀ r, (D.packet r).1 = xor r.2.val (word (D.coord (D.tgt r))) := by
  obtain ⟨f,packet,hx,ho,hi⟩ :=
    balanced_layout owners few mass room cap pos code xor word xor_left
  exact ⟨f, packet, ho, hi, displacement_eq owners f code packet ho hi xor word hx⟩

end
end Sudoku.Frontier.SimplexOffsetLayout
