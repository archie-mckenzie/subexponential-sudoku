import Mathlib

/-! Reducing rational arithmetic modulo a composite integer. Only the
denominator has to be invertible, with no field assumption on the target. -/
namespace Sudoku.Frontier.SimplexModReduce
noncomputable section

variable {m : ℕ} {x y : ℚ} {r s : ZMod m}

def Represents (q : ℚ) (z : ZMod m) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 0 < d ∧ IsUnit (d : ZMod m) ∧ q * d = a ∧ z * d = a

theorem Represents.unique (h : Represents x r) (k : Represents x s) : r = s := by
  obtain ⟨a,d,_,hd,hx,hr⟩ := h
  obtain ⟨b,e,_,he,hy,hs⟩ := k
  have eqQ : (a : ℚ) * e = b * (d : ℚ) := by rw [← hx,← hy]; ring
  have eqZ : a * (e : ℤ) = b * (d : ℤ) := by exact_mod_cast eqQ
  have eqR : (a : ZMod m) * e = b * (d : ZMod m) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod m)) eqZ
  apply (hd.mul he).mul_left_inj.mp
  rw [← mul_assoc,hr,eqR,← hs]
  ring

theorem Represents.zero (m : ℕ) : Represents 0 (0 : ZMod m) :=
  ⟨0,1,by decide,by simp,by simp,by simp⟩

theorem Represents.one (m : ℕ) : Represents 1 (1 : ZMod m) :=
  ⟨1,1,by decide,by simp,by simp,by simp⟩

theorem Represents.add (h : Represents x r) (k : Represents y s) : Represents (x+y) (r+s) := by
  obtain ⟨a,d,pd,hd,hx,hr⟩ := h
  obtain ⟨b,e,pe,he,hy,hs⟩ := k
  refine ⟨a * (e:ℤ) + b * (d:ℤ),d*e,by positivity,?_,?_,?_⟩
  · rw [Nat.cast_mul]; exact hd.mul he
  · push_cast
    rw [← hx,← hy]
    ring
  · push_cast
    rw [← hr,← hs]
    ring

theorem Represents.neg (h : Represents x r) : Represents (-x) (-r) := by
  obtain ⟨a,d,pd,hd,hx,hr⟩ := h
  exact ⟨-a,d,pd,hd,by rw [neg_mul,hx,Int.cast_neg],by rw [neg_mul,hr,Int.cast_neg]⟩

theorem Represents.mul (h : Represents x r) (k : Represents y s) : Represents (x*y) (r*s) := by
  obtain ⟨a,d,pd,hd,hx,hr⟩ := h
  obtain ⟨b,e,pe,he,hy,hs⟩ := k
  refine ⟨a*b,d*e,by positivity,?_,?_,?_⟩
  · rw [Nat.cast_mul]; exact hd.mul he
  · push_cast
    rw [← hx,← hy]
    ring
  · push_cast
    rw [← hr,← hs]
    ring

def domain (m : ℕ) : Subring ℚ where
  carrier := {q | ∃ z : ZMod m, Represents q z}
  one_mem' := ⟨1,Represents.one m⟩
  mul_mem' := by
    rintro x y ⟨r,h⟩ ⟨s,k⟩
    exact ⟨r*s,h.mul k⟩
  zero_mem' := ⟨0,Represents.zero m⟩
  add_mem' := by
    rintro x y ⟨r,h⟩ ⟨s,k⟩
    exact ⟨r+s,h.add k⟩
  neg_mem' := by
    rintro x ⟨r,h⟩
    exact ⟨-r,h.neg⟩

theorem exists_rep (x : domain m) : ∃ z : ZMod m, Represents x.val z := x.property

def reduce (m : ℕ) : domain m →+* ZMod m where
  toFun x := (exists_rep x).choose
  map_one' := (exists_rep 1).choose_spec.unique (Represents.one m)
  map_zero' := (exists_rep 0).choose_spec.unique (Represents.zero m)
  map_mul' x y := (exists_rep _).choose_spec.unique
    ((exists_rep x).choose_spec.mul (exists_rep y).choose_spec)
  map_add' x y := (exists_rep _).choose_spec.unique
    ((exists_rep x).choose_spec.add (exists_rep y).choose_spec)

theorem reduced (x : domain m) : Represents x.val (reduce m x) :=
  (exists_rep x).choose_spec

theorem inv_mem {d : ℕ} (hd : 0 < d) (unit : IsUnit (d : ZMod m)) :
    (d : ℚ)⁻¹ ∈ domain m := by
  obtain ⟨u,hu⟩ := unit
  refine ⟨(↑u⁻¹ : ZMod m),1,d,hd,⟨u,hu⟩,?_,?_⟩
  · rw [inv_mul_cancel₀ (by positivity),Int.cast_one]
  · simp [←hu]

theorem inv_factorial {u d : ℕ} (hu : IsUnit ((Nat.factorial u : ℕ) : ZMod m))
    (hd : 0 < d) (le : d ≤ u) : (d : ℚ)⁻¹ ∈ domain m := by
  apply inv_mem hd
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hd le)) hu

theorem inv_delta {u a b : ℕ} (hu : IsUnit ((Nat.factorial u : ℕ) : ZMod m))
    (ha : a ≤ u) (hb : b ≤ u) (hne : a ≠ b) :
    ((a : ℚ) - (b : ℚ))⁻¹ ∈ domain m := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← neg_sub, inv_neg, ← Nat.cast_sub h.le]
    exact (domain m).neg_mem (inv_factorial hu (by omega) (by omega))
  · rw [← Nat.cast_sub h.le]
    exact inv_factorial hu (by omega) (by omega)

end
end Sudoku.Frontier.SimplexModReduce
