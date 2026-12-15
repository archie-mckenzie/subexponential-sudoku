import Sudoku.Offset.SimplexOffsetFree

/-! Deterministic generation of the real-slot injection. Given enumerations
of the targets and slots, the second return value counts the exact number
of slot eligibility tests executed. A test checks the old positions and
loads at the finitely many owners of the new target. -/

namespace Sudoku.Frontier.SimplexOffsetScan
open Finset SimplexOffsetBalance

variable {T X Z : Type*} [DecidableEq T] [DecidableEq X] [DecidableEq Z]
    {B H d m : ℕ} (owners : T → Finset X)

def accept (H : ℕ) (s : Finset T) (f : T → Z × Fin B) (t : T) (p : Z × Fin B) : Bool :=
  decide ((∀ a ∈ s, f a ≠ p) ∧ ∀ x ∈ owners t, load owners s f x p.1 < H)

omit [DecidableEq T] in
theorem accepted (s : Finset T) (f : T → Z × Fin B) (t : T) (p : Z × Fin B) :
    accept owners H s f t p = true ↔ p ∉ s.image f ∧
      ∀ x ∈ owners t, load owners s f x p.1 < H := by
  simp [accept, mem_image]

def first {Y : Type*} (ok : Y → Bool) (seed : Y) : List Y → Y × ℕ
  | [] => (seed,0)
  | y :: ys =>
    if ok y then (y,1) else
      let v := first ok seed ys
      (v.1,v.2+1)

theorem first_spec {Y : Type*} (ok : Y → Bool) (seed : Y) (ys : List Y) :
    (first ok seed ys).2 ≤ ys.length ∧
    ((∃ y ∈ ys, ok y = true) → ok (first ok seed ys).1 = true) := by
  induction ys with
  | nil => simp [first]
  | cons y ys ih =>
    rw [first]
    split
    next h => simp [h]
    next h =>
      refine ⟨Nat.succ_le_succ ih.1,fun hex => ih.2 ?_⟩
      obtain ⟨a,ha,he⟩ := hex
      rcases List.mem_cons.mp ha with rfl|hm
      · exact False.elim (h he)
      · exact ⟨a,hm,he⟩

def run (H : ℕ) (seed : Z × Fin B) (slots : List (Z × Fin B)) :
    List T → (T → Z × Fin B) × ℕ
  | [] => (fun _ => seed,0)
  | t :: ts =>
    let old := run H seed slots ts
    let step := first (accept owners H ts.toFinset old.1 t) seed slots
    (Function.update old.1 t step.1, old.2 + step.2)

theorem tests (H : ℕ) (seed : Z × Fin B) (slots : List (Z × Fin B)) (ts : List T) :
    (run owners H seed slots ts).2 ≤ ts.length * slots.length := by
  induction ts with
  | nil => simp [run]
  | cons t ts ih =>
    rw [run, List.length_cons,Nat.add_mul,one_mul]
    exact Nat.add_le_add ih (first_spec ..).1

theorem update {s : Finset T} {f : T → Z × Fin B} {t : T} {p : Z × Fin B}
    (ht : t ∉ s) (hf : Set.InjOn f s) (hload : ∀ x z, load owners s f x z ≤ H)
    (yes : accept owners H s f t p = true) :
    let g := Function.update f t p
    Set.InjOn g (insert t s : Finset T) ∧ ∀ x z, load owners (insert t s) g x z ≤ H := by
  obtain ⟨hp,hp'⟩ := (accepted owners _ _ _ _).mp yes
  intro g
  have he : g t = p := Function.update_self ..
  have hs : ∀ a ∈ s, g a = f a := by
    intro a ha
    exact Function.update_of_ne (by rintro rfl; contradiction) _ _
  constructor
  · intro a ha b hb e
    rcases mem_insert.mp ha with rfl | hsa <;> rcases mem_insert.mp hb with rfl | hsb
    · rfl
    · exact False.elim (hp (mem_image.mpr ⟨b,hsb,(hs b hsb).symm.trans (e.symm.trans he)⟩))
    · exact False.elim (hp (mem_image.mpr ⟨a,hsa,(hs a hsa).symm.trans (e.trans he)⟩))
    · exact hf hsa hsb ((hs a hsa).symm.trans (e.trans (hs b hsb)))
  · intro x z
    have eq : (s.filter fun a => x ∈ owners a ∧ (g a).1 = z) =
        (s.filter fun a => x ∈ owners a ∧ (f a).1 = z) := by
      exact filter_congr fun a ha => by rw [hs a ha]
    unfold load
    rw [filter_insert, eq]
    split
    next hy =>
      apply (card_insert_le ..).trans
      have l := hp' x hy.1
      rw [← he, hy.2] at l
      exact l
    next => exact hload x z

variable [Fintype T] [Fintype Z]
    (seed : Z × Fin B) (slots : List (Z × Fin B))
    (allSlots : ∀ p, p ∈ slots)
    (few : ∀ t, (owners t).card ≤ d)
    (mass : ∀ x, (univ.filter fun t => x ∈ owners t).card ≤ m)
    (room : 2 * Fintype.card T ≤ Fintype.card Z * B)
    (cap : 4 * d * m ≤ Fintype.card Z * H) (pos : 0 < H)

include allSlots few mass room cap pos

theorem invariant (ts : List T) (nd : ts.Nodup) :
    let f := (run owners H seed slots ts).1
    Set.InjOn f ts.toFinset ∧ ∀ x z, load owners ts.toFinset f x z ≤ H := by
  induction ts with
  | nil => simp [load]
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.nodup_cons.mp nd
    have hn : t ∉ ts.toFinset := by simpa using ht
    let f := (run owners H seed slots ts).1
    obtain ⟨p,hp⟩ := free_slot owners _ f t hn (few t) mass room cap pos
    have ok := (first_spec (accept owners H ts.toFinset f t) seed slots).2
      ⟨p,allSlots p,(accepted owners _ _ _ _).mpr hp⟩
    rw [run, List.toFinset_cons]
    exact update owners hn (ih hs).1 (ih hs).2 ok

theorem correct (ts : List T) (nd : ts.Nodup) (allTargets : ∀ t, t ∈ ts) :
    let out := run owners H seed slots ts
    Function.Injective out.1 ∧
      (∀ x z, (univ.filter fun t => x ∈ owners t ∧ (out.1 t).1 = z).card ≤ H) ∧
      out.2 ≤ Fintype.card T * slots.length := by
  have inv := invariant owners seed slots allSlots few mass room cap pos ts nd
  have h : ts.toFinset = univ := by ext t; simp [allTargets t]
  have len : ts.length = Fintype.card T := by
    rw [← List.toFinset_card_of_nodup nd,h,card_univ]
  dsimp only at inv
  rw [h] at inv
  exact ⟨fun _ _ e => inv.1 (mem_univ _) (mem_univ _) e,inv.2,by
    rw [← len]; exact tests ..⟩

end Sudoku.Frontier.SimplexOffsetScan
