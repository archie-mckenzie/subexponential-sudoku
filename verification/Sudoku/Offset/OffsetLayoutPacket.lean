import Sudoku.Offset.SimplexOffsetNative

/-! Number requests within a fixed word and bin by counting strictly
earlier targets.  The order is an explicit input to the construction.
The same enumeration can be scanned on the bit machine. -/
namespace Sudoku.Frontier.Offset.Layout
open Finset SimplexOffsetPacking SimplexOffset SimplexOffsetBits

variable {T A : Type} {u K D H n : ℕ}

private def before (idx : T ≃ Fin n) (s : Finset T) [DecidableEq T] (t : T) :=
  univ.filter fun j => j.val < (idx t).val ∧ idx.symm j ∈ s

private theorem before_lt (idx : T ≃ Fin n) (s : Finset T) [DecidableEq T]
    (a b : ↥s) (h : (idx a.val).val < (idx b.val).val) :
    (before idx s a.val).card < (before idx s b.val).card := by
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨_,lt,mem⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,lt.trans h,mem⟩
  · intro sub
    have he : idx a.val ∈ before idx s b.val :=
      mem_filter.mpr ⟨mem_univ _,h,by simp⟩
    exact (lt_irrefl _) (mem_filter.mp (sub he)).2.1

private def rank [DecidableEq T] (idx : T ≃ Fin n) (s : Finset T) (lim : s.card ≤ H) :
    ↥s ↪ Fin H where
  toFun t := ⟨(before idx s t.val).card,by
    have h : (before idx s t.val).card < (s.image idx).card := by
      apply card_lt_card
      constructor
      · intro j hj
        exact mem_image.mpr ⟨_, (mem_filter.mp hj).2.2, idx.apply_symm_apply _⟩
      · intro sub
        have he := sub (mem_image_of_mem idx t.property)
        exact (lt_irrefl _) (mem_filter.mp he).2.1
    exact h.trans_le (card_image_le.trans lim)⟩
  inj' := by
    intro a b eq
    have he : (before idx s a.val).card = (before idx s b.val).card := congrArg Fin.val eq
    rcases lt_trichotomy (idx a.val).val (idx b.val).val with lt|e|gt
    · exact (ne_of_lt (before_lt idx s a b lt) he).elim
    · exact Subtype.ext (idx.injective (Fin.ext e))
    · exact (ne_of_lt (before_lt idx s b a gt) he.symm).elim

variable [Fintype T] [DecidableEq A] (idx : T ≃ Fin n) (owner : T → Word u)
    (owners : T → Finset (Word u)) (f : T ↪ Slot A u K D)
    (code : (Word u × A) ↪ Fin K)
    (load : ∀ x z, (univ.filter fun t => x ∈ owners t ∧ (f t).1 = z).card ≤ H)

noncomputable def route : Routing T A u K D H := by
  classical
  let fiber (x : Word u) (z : (Word u × A) × Fin K) :=
    univ.filter fun t => x ∈ owners t ∧ (f t).1 = z
  let number (x : Word u) (z : (Word u × A) × Fin K) : ↥(fiber x z) ↪ Fin H :=
    rank idx (fiber x z) (load x z)
  let member (r : Request owners) : ↥(fiber r.2.val (f r.1).1) :=
    ⟨r.1, mem_filter.mpr ⟨mem_univ _,r.2.property,rfl⟩⟩
  let shift (t : T) : Fin (2*K) :=
    ⟨(f t).1.2.val + K - (code (f t).1.1).val, by omega⟩
  let packet (r : Request owners) : Packet (Word u) K H :=
    (SimplexOffsetBits.xor r.2.val (f r.1).1.1.1, shift r.1,
      number r.2.val (f r.1).1 (member r))
  refine ⟨owner, owners, f, code, packet, fun _ => rfl, fun _ => rfl, ?_⟩
  intro r r' hp hj
  have he := congrArg (fun p : Packet (Word u) K H => p.2.1.val) hp
  have hg : (f r.1).1.1 = (f r'.1).1.1 := by
    apply code.injective
    apply Fin.ext
    dsimp only [packet, shift] at he
    have := congrArg Fin.val hj
    omega
  have hx : r.2.val = r'.2.val := by
    have e := congrArg Prod.fst hp
    dsimp only [packet] at e
    rw [hg] at e
    exact SimplexOffsetBits.xor_left _ _ _ e
  have recover {x x' : Word u} {z z' : (Word u × A) × Fin K}
      (a : ↥(fiber x z)) (b : ↥(fiber x' z')) (ex : x = x') (ez : z = z')
      (en : number x z a = number x' z' b) : a.val = b.val := by
    subst x' z'
    exact congrArg Subtype.val ((number x z).injective en)
  have ht : r.1 = r'.1 := recover (member r) (member r') hx (Prod.ext hg hj)
    (congrArg (fun p => p.2.2) hp)
  obtain ⟨t,x⟩ := r
  obtain ⟨t',x'⟩ := r'
  change t = t' at ht
  subst t'
  have h : x = x' := Subtype.ext hx
  rw [h]

theorem token (r : Request owners) :
    ((route idx owner owners f code load).packet r).2.2.val =
      (univ.filter fun j : Fin n => j.val < (idx r.1).val ∧
        r.2.val ∈ owners (idx.symm j) ∧ (f (idx.symm j)).1 = (f r.1).1).card := by
  classical
  change (before idx (univ.filter fun t => r.2.val ∈ owners t ∧ (f t).1 = (f r.1).1) r.1).card = _
  simp only [before, mem_filter, mem_univ, true_and]

end Sudoku.Frontier.Offset.Layout
