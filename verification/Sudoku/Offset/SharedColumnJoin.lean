import Sudoku.Offset.CauchyJoin

/-! A determinant with one shared variable per column-symbol pair.
Each row selects one incidence. Squaring removes the sign deterministically. -/

namespace Sudoku.Frontier.SharedColumnJoin
open Finset CauchyJoin ThirdDigitJoin
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def incidence (v : X → X) : Matrix X X ℚ :=
  Matrix.of fun x y => if v x = y then 1 else 0

theorem square (v : X → X) :
    (incidence v).det ^ 2 = if Function.Injective v then 1 else 0 := by
  classical
  split
  next h =>
    have e : incidence v * (incidence v).transpose = 1 := by
      ext x y
      simp [Matrix.mul_apply,incidence,Matrix.one_apply,h.eq_iff,eq_comm]
    have d := congrArg Matrix.det e
    simpa [Matrix.det_mul,Matrix.det_transpose,sq] using d
  next h =>
    unfold Function.Injective at h
    push Not at h
    obtain ⟨x,y,hxy,hne⟩ := h
    have z : (incidence v).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by funext i; simp [incidence,hxy])
    rw [z]
    norm_num

variable {b : ℕ}

def target (f : Completion b) (x : Cell b) : Cell b := (x.2,f x)

theorem right_iff (f : Completion b) :
    RightOK f ↔ Function.Injective (target f) := by
  constructor
  · rintro h ⟨r,c⟩ ⟨s,d⟩ e
    obtain ⟨a,g⟩ := Prod.mk.inj e
    dsimp only at a
    subst d
    exact Prod.ext ((h c _).unique g rfl) rfl
  · intro h c z
    obtain ⟨⟨r,d⟩,e⟩ := (Fintype.bijective_iff_injective_and_card (target f)).mpr ⟨h,rfl⟩ |>.2 (c,z)
    obtain ⟨a,g⟩ := Prod.mk.inj e
    dsimp only at a
    subst d
    refine ⟨r,g,fun s hs => ?_⟩
    exact congrArg Prod.fst (h (show target f (s,c) = target f (r,c) from Prod.ext rfl (hs.trans g.symm)))

abbrev Port (b : ℕ) := Cell b → Cell b → Cell b → ℚ
def identityPort (b : ℕ) : Port b :=
  fun _ z y => if z = y then 1 else 0

def form (K : Port b) (f : Completion b) : Matrix (Cell b) (Cell b) ℚ :=
  Matrix.of fun x y => K x (target f x) y

open scoped Classical

def sumSquares (B : Board b) (R U mask : Finset (Candidate b)) (K : Port b) :=
  ∑ f ∈ univ.filter (LeftOK B R U mask), (form K f).det ^ 2

theorem count (B : Board b) (R U mask : Finset (Candidate b)) :
    sumSquares B R U mask (identityPort b) =
    ((univ.filter (fun f => Joint B R U f ∧ candidateSet f ⊆ mask)).card : ℚ) := by
  have eq : univ.filter (fun f => Joint B R U f ∧ candidateSet f ⊆ mask) =
      (univ.filter (LeftOK B R U mask)).filter (fun f => Function.Injective (target f)) := by
    ext f
    simp [← compatible,right_iff]
  have e (f : Completion b) : form (identityPort b) f = incidence (target f) := rfl
  rw [eq]
  unfold sumSquares
  simp_rw [e,square]
  rw [← sum_filter]
  simp

end
end Sudoku.Frontier.SharedColumnJoin
