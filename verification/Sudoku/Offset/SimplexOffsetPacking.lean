import Mathlib
import Sudoku.Offset.SimplexOffsetBalance

/-! Assign genuine owner requests to offset packets. A packet fixes the
displacement, a translated auxiliary coordinate and a token within an
owner's fiber. Its requests then have distinct auxiliary coordinates. -/

namespace Sudoku.Frontier.SimplexOffsetPacking

open Finset

abbrev Request {T X : Type*} (owners : T → Finset X) := Σ t : T, ↥(owners t)

abbrev Packet (X : Type*) (K H : ℕ) := X × Fin (2*K) × Fin H

theorem card_packet (X : Type*) [Fintype X] (K H : ℕ) :
    Fintype.card (Packet X K H) = Fintype.card X * (2*K*H) := by
  simp [Packet, Fintype.card_prod]

variable {T X G : Type*} [Fintype T] [DecidableEq X] [DecidableEq G] {K B H : ℕ}

/-- Number each fiber separately. Equal tokens recover the ticket once
the two arguments indexing the fiber have been recovered. -/
private theorem tokens {Z : Type*} [DecidableEq Z] (owners : T → Finset X)
    (site : T → Z) (load : ∀ x z, (univ.filter fun t => x ∈ owners t ∧ site t = z).card ≤ H) :
    ∃ token : Request owners → Fin H, ∀ r r', r.2.val = r'.2.val →
      site r.1 = site r'.1 → token r = token r' → r = r' := by
  let fiber (x : X) (z : Z) := univ.filter fun t => x ∈ owners t ∧ site t = z
  have exists_code (x : X) (z : Z) : Nonempty (↥(fiber x z) ↪ Fin H) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_coe, Fintype.card_fin, fiber] using load x z)
  let number (x : X) (z : Z) := Classical.choice (exists_code x z)
  let member (r : Request owners) : ↥(fiber r.2.val (site r.1)) :=
    ⟨r.1, mem_filter.mpr ⟨mem_univ _,r.2.property,rfl⟩⟩
  have recover {x x' : X} {z z' : Z} (u : ↥(fiber x z)) (v : ↥(fiber x' z'))
      (hx : x = x') (hz : z = z') (he : number x z u = number x' z' v) :
      u.val = v.val := by
    subst x' z'
    exact congrArg Subtype.val ((number x z).injective he)
  refine ⟨fun r => number r.2.val (site r.1) (member r), ?_⟩
  intro r r' hx hz he
  have ht : r.1 = r'.1 := recover (member r) (member r') hx hz he
  obtain ⟨t,x⟩ := r
  obtain ⟨t',x'⟩ := r'
  change t = t' at ht
  subst t'
  have h : x = x' := Subtype.ext hx
  rw [h]

/-- The translated coordinate recovers the group label given the auxiliary
coordinate. Cancellation recovers the owner, so the fiber token suffices. -/
theorem layout (owners : T → Finset X) (f : T ↪ (G × Fin K) × Fin B)
    (load : ∀ x z, (univ.filter fun t => x ∈ owners t ∧ (f t).1 = z).card ≤ H)
    (code : G ↪ Fin K) (xor : X → X → X) (word : G → X)
    (xor_left : ∀ w x x', xor x w = xor x' w → x = x') :
    ∃ packet : Request owners → Packet X K H,
      (∀ r, (packet r).1 = xor r.2.val (word (f r.1).1.1)) ∧
      (∀ r, (packet r).2.1.val = (f r.1).1.2.val + K - (code (f r.1).1.1).val) ∧
      (∀ r r', packet r = packet r' → (f r.1).1.2 = (f r'.1).1.2 → r = r') := by
  obtain ⟨token,recover⟩ := tokens owners (fun t => (f t).1) load
  let shift (t : T) : Fin (2*K) :=
    ⟨(f t).1.2.val + K - (code (f t).1.1).val, by omega⟩
  let packet (r : Request owners) : Packet X K H :=
    (xor r.2.val (word (f r.1).1.1), shift r.1, token r)
  refine ⟨packet, fun _ => rfl, fun _ => rfl, ?_⟩
  intro r r' hp hj
  have he := congrArg (fun p : Packet X K H => p.2.1.val) hp
  have hg : (f r.1).1.1 = (f r'.1).1.1 := by
    apply code.injective
    apply Fin.ext
    dsimp only [packet, shift] at he
    have := congrArg Fin.val hj
    omega
  apply recover r r' _ (Prod.ext hg hj) (congrArg (fun p => p.2.2) hp)
  have hx := congrArg Prod.fst hp
  dsimp only [packet] at hx
  rw [hg] at hx
  exact xor_left _ _ _ hx

/-- Choose a balanced placement and simultaneously supply packets for all
the genuine requests at the resulting locations. -/
theorem balanced_layout [Fintype G] {d m : ℕ} (owners : T → Finset X)
    (few : ∀ t, (owners t).card ≤ d)
    (mass : ∀ x, (univ.filter fun t => x ∈ owners t).card ≤ m)
    (room : 2 * Fintype.card T ≤ Fintype.card (G × Fin K) * B)
    (cap : 4 * d * m ≤ Fintype.card (G × Fin K) * H) (pos : 0 < H)
    (code : G ↪ Fin K) (xor : X → X → X) (word : G → X)
    (xor_left : ∀ w x x', xor x w = xor x' w → x = x') :
    ∃ (f : T ↪ (G × Fin K) × Fin B) (packet : Request owners → Packet X K H),
      (∀ r, (packet r).1 = xor r.2.val (word (f r.1).1.1)) ∧
      (∀ r, (packet r).2.1.val = (f r.1).1.2.val + K - (code (f r.1).1.1).val) ∧
      (∀ r r', packet r = packet r' → (f r.1).1.2 = (f r'.1).1.2 → r = r') := by
  obtain ⟨f,load⟩ := SimplexOffsetBalance.balance owners few mass room cap pos
  exact ⟨f, layout owners f load code xor word xor_left⟩

end Sudoku.Frontier.SimplexOffsetPacking
