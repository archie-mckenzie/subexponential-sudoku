import Sudoku.Offset.SimplexCall
import Mathlib.Data.Fintype.BigOperators

/-! Inactive sites carry their canonical default. Restriction to either color
therefore gives a true Cartesian product of choices, with no multiplicity. -/
namespace Sudoku.Frontier.SimplexCall
open Finset
open scoped Classical
noncomputable section

variable {W : Pool} {K I A Y : Type}

theorem mem_live (W : Pool) (s : Finset W.X) (a : Pick W) :
    a ∈ live W s ↔ ∀ x ∉ s, a x = W.base x := by
  simp [live]

def liveEquiv (W : Pool) (s : Finset W.X) :
    ↥(live W s) ≃ (∀ x : ↥s, W.OptionAt x.val) where
  toFun a x := a.val x.val
  invFun b :=
    ⟨fun x => if hx : x ∈ s then b ⟨x,hx⟩ else W.base x,
      (mem_live W s _).mpr (fun x hx => by simp [hx])⟩
  left_inv a := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, (mem_live W s _).mp a.property x hx]
  right_inv b := by
    funext x
    simp [x.property]

theorem card_live (W : Pool) (s : Finset W.X) :
    (live W s).card = ∏ x ∈ s, Fintype.card (W.OptionAt x) := by
  rw [← Fintype.card_coe, Fintype.card_congr (liveEquiv W s), Fintype.card_pi]
  exact prod_attach s (fun x => Fintype.card (W.OptionAt x))

section
variable {P F : Type} {u h S J : ℕ}

theorem Route.active_card (r : Route W I P F u h S J) : r.active.card = 2^u := by
  have eq := Fintype.card_congr (Equiv.ofBijective _ r.bij)
  simpa [SimplexTaperPacket.Word, Fintype.card_fun] using eq

theorem Route.live_le (r : Route W I P F u h S J) {n : ℕ}
    (hn : ∀ x, Fintype.card (W.OptionAt x) ≤ n) :
    (live W r.active).card ≤ n^(2^u) := by
  rw [card_live, ← r.active_card]
  exact (prod_le_prod (s := r.active) (fun i _ => hn i)).trans_eq (prod_const _)

end

private def restrictColor (c : W.X → Bool) (b : Bool) (a : Pick W) : Pick W :=
  fun x => if c x = b then a x else W.base x

private def pasteColor (c : W.X → Bool) (p : Pick W × Pick W) : Pick W :=
  fun x => if c x = true then p.2 x else p.1 x

private theorem restrict_mem (s : Finset W.X) (c : W.X → Bool) (b : Bool)
    (a : Pick W) (ha : a ∈ live W s) :
    restrictColor c b a ∈ live W (part s c b) := by
  rw [mem_live] at ha ⊢
  intro x hx
  by_cases e : c x = b
  · have ne : x ∉ s := fun hs => hx (mem_filter.mpr ⟨hs,e⟩)
    simp [restrictColor,e,ha x ne]
  · simp [restrictColor,e]

private theorem restrict_agree (s : Finset W.X) (c : W.X → Bool) (b : Bool)
    (a : Pick W) : Agrees (part s c b) a (restrictColor c b a) :=
  fun _ hx => (ite_eq_left (mem_filter.mp hx).2).symm

theorem Reads.supports {site : I → W.X} {M : Pick W → Matrix (I ⊕ A) Y K}
    (h : Reads site M) {s : Finset W.X} (hs : ∀ i, site i ∈ s) : Supports s M := by
  intro a b hab
  apply Matrix.ext
  intro i j
  cases i with
  | inl i => exact congrFun (h.row a b i (hab _ (hs i))) j
  | inr i => exact congrFun (h.extra a b i) j

variable [CommRing K]

private theorem weight_split (s : Finset W.X) (c : W.X → Bool)
    (t : ∀ x, W.OptionAt x → K) (a : Pick W) :
    weight s t a =
      weight (part s c false) t (restrictColor c false a) *
      weight (part s c true) t (restrictColor c true a) := by
  have hu : part s c false ∪ part s c true = s := by
    ext x
    cases e : c x <;> simp [part,e]
  have hd : Disjoint (part s c false) (part s c true) := by
    refine disjoint_left.mpr fun x hx h => ?_
    exact Bool.false_ne_true ((mem_filter.mp hx).2.symm.trans (mem_filter.mp h).2)
  have h (b : Bool) : weight (part s c b) t a = weight (part s c b) t (restrictColor c b a) :=
    prod_congr rfl fun x hx => congrArg (t x) (restrict_agree s c b a x hx)
  rw [← h, ← h, weight, weight, weight, ← prod_union hd, hu]

theorem split_live (s : Finset W.X) (c : W.X → Bool)
    (t : ∀ x, W.OptionAt x → K) (f : Bool → Pick W → K)
    (hf : ∀ b, Supports (part s c b) (f b)) :
    (∑ a ∈ live W s, weight s t a * f false a * f true a) =
      (∑ a ∈ live W (part s c false), weight (part s c false) t a * f false a) *
      (∑ a ∈ live W (part s c true), weight (part s c true) t a * f true a) := by
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun a _ => (restrictColor c false a, restrictColor c true a))
    (fun p _ => pasteColor c p) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_product.mpr ⟨restrict_mem s c false a ha,restrict_mem s c true a ha⟩
  · rintro ⟨l,r⟩ hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    rw [mem_live] at hl hr ⊢
    intro x hx
    have he (b : Bool) : x ∉ part s c b := fun h => hx (mem_filter.mp h).1
    simp only [pasteColor]
    split
    · exact hr _ (he _)
    · exact hl _ (he _)
  · intro a _
    funext x
    cases e : c x <;> simp [pasteColor,restrictColor,e]
  · rintro ⟨l,r⟩ hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    rw [mem_live] at hl hr
    apply Prod.ext
    · funext x
      cases e : c x with
      | false => simp [restrictColor,pasteColor,e]
      | true => simpa [restrictColor,e] using (hl x (by simp [part,e])).symm
    · funext x
      cases e : c x with
      | true => simp [restrictColor,pasteColor,e]
      | false => simpa [restrictColor,e] using (hr x (by simp [part,e])).symm
  · intro a _
    rw [weight_split s c t a, hf false _ _ (restrict_agree s c false a),
      hf true _ _ (restrict_agree s c true a)]
    ac_rfl

end
end Sudoku.Frontier.SimplexCall
