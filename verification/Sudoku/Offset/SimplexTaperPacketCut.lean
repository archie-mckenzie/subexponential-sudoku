import Sudoku.Offset.SimplexTaperPacket
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fin.Tuple.Basic

/-! Restriction of a word register to one color of a selected bit. -/
namespace Sudoku.Frontier.SimplexTaperPacket
open Finset Kronecker
open SimplexTaperShellPoly (Key)
noncomputable section

variable {u h S J : ℕ} {K : Type} [CommRing K]
local notation "Long" => Slot (u+1) h S J
local notation "Short" => Slot u h S J
local notation "Full" => Matrix Long Long K
local notation "Part" => Matrix Short Short K
local notation "Aux" => Matrix (Key h S J) (Key h S J) K

def ins (i : Fin (u+1)) (c : Bool) (x : Short) : Long :=
  (i.insertNth (α := fun _ => Bool) c x.1,x.2)

theorem ins_bit (i : Fin (u+1)) (c : Bool) (x : Short) : (ins i c x).1 i = c :=
  Fin.insertNth_apply_same (α := fun _ => Bool) i c x.1

theorem ins_injective (i : Fin (u+1)) (c : Bool) :
    Function.Injective (ins (h := h) (S := S) (J := J) i c) := by
  intro x y eq
  have dx := congrArg Prod.fst eq
  have dy := congrArg Prod.snd eq
  exact Prod.ext (Fin.insertNth_right_injective (α := fun _ => Bool) c dx) dy

theorem ins_exists (i : Fin (u+1)) (x : Long) (c : Bool) (hx : x.1 i = c) :
    ∃ y : Short, ins i c y = x :=
  ⟨(i.removeNth x.1,x.2),Prod.ext (Fin.insertNth_eq_iff.mpr ⟨hx.symm,rfl⟩) rfl⟩

def cut (i : Fin (u+1)) (c : Bool) (A : Full) : Part :=
  A.submatrix (ins i c) (ins i c)

def Local (i : Fin (u+1)) (A : Full) : Prop :=
  ∀ x y, x.1 i ≠ y.1 i → A x y = 0

variable {A B : Matrix (Slot (u+1) h S J) (Slot (u+1) h S J) K} {i : Fin (u+1)}

theorem Local.one (i : Fin (u+1)) : Local i (1 : Full) := by
  intro x y ne
  have hxy : x ≠ y := fun eq => ne (eq ▸ rfl)
  simp [hxy]

theorem Local.add (ha : Local i A) (hb : Local i B) : Local i (A+B) := by
  intro x y ne
  simp [ha x y ne,hb x y ne]

theorem Local.sub (ha : Local i A) (hb : Local i B) : Local i (A-B) := by
  intro x y ne
  simp [ha x y ne,hb x y ne]

theorem Local.smul (ha : Local i A) (k : K) : Local i (k • A) := by
  intro x y ne
  simp [ha x y ne]

theorem Local.mul (ha : Local i A) (hb : Local i B) : Local i (A*B) := by
  intro x y ne
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  by_cases e : x.1 i = z.1 i
  · rw [hb z y (e ▸ ne),mul_zero]
  · rw [ha x z e,zero_mul]

theorem cut_one (i : Fin (u+1)) (c : Bool) : cut i c (1 : Full) = 1 := by
  ext x y
  simp [cut,Matrix.one_apply,(ins_injective i c).eq_iff]

theorem cut_add (i : Fin (u+1)) (c : Bool) (A B : Full) :
    cut i c (A+B) = cut i c A + cut i c B := rfl

theorem cut_sub (i : Fin (u+1)) (c : Bool) (A B : Full) :
    cut i c (A-B) = cut i c A - cut i c B := rfl

theorem cut_smul (i : Fin (u+1)) (c : Bool) (k : K) (A : Full) :
    cut i c (k • A) = k • cut i c A := rfl

theorem cut_mul (c : Bool) (ha : Local i A) (_hb : Local i B) :
    cut i c (A*B) = cut i c A * cut i c B := by
  ext x y
  change (A*B) (ins i c x) (ins i c y) = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let f := fun z : Long => A (ins i c x) z * B z (ins i c y)
  change (∑ z : Long, f z) = ∑ z : Short, f (ins i c z)
  rw [← sum_image (ins_injective i c).injOn]
  symm
  refine sum_subset (subset_univ _) fun z _ hz => ?_
  have ne : (ins i c x).1 i ≠ z.1 i := by
    rw [ins_bit]
    intro e
    obtain ⟨w,hw⟩ := ins_exists i z c e.symm
    exact hz (mem_image.mpr ⟨w,mem_univ _,hw⟩)
  exact (congrArg (· * B z (ins i c y)) (ha _ _ ne)).trans (zero_mul _)

theorem local_bit (A : Aux) {i j : Fin (u+1)} (ne : j ≠ i) :
    Local i (bit K j ⊗ₖ A) := by
  intro x y diff
  exact (congrArg (· * A x.2 y.2) (bit_local K ne diff)).trans (zero_mul _)

theorem local_aux (i : Fin (u+1)) (A : Aux) :
    Local i ((1 : Matrix (Word (u+1)) (Word (u+1)) K) ⊗ₖ A) := by
  intro x y diff
  have ne : x.1 ≠ y.1 := fun eq => diff (congrFun eq i)
  simp [ne]

theorem cut_bit (i : Fin (u+1)) (c : Bool) (j : Fin u) (A : Aux) :
    cut i c (bit K (i.succAbove j) ⊗ₖ A) = bit K j ⊗ₖ A := by
  ext x y
  simp [cut,ins,bit,← Fin.insertNth_update,Fin.insertNth_inj]

theorem cut_aux (i : Fin (u+1)) (c : Bool) (A : Aux) :
    cut i c ((1 : Matrix (Word (u+1)) (Word (u+1)) K) ⊗ₖ A) =
      (1 : Matrix (Word u) (Word u) K) ⊗ₖ A := by
  ext x y
  simp [cut,ins,Matrix.one_apply,Fin.insertNth_inj]

theorem local_list (i : Fin (u+1)) (L : List Full) (hL : ∀ A ∈ L, Local i A) :
    Local i L.prod := by
  induction L with
  | nil => exact Local.one i
  | cons A L ih =>
    rw [List.prod_cons]
    exact (hL A (by simp)).mul (ih (fun B hb => hL B (by simp [hb])))

theorem cut_list (i : Fin (u+1)) (c : Bool) (L : List Full) (hL : ∀ A ∈ L, Local i A) :
    cut i c L.prod = (L.map (cut i c)).prod := by
  induction L with
  | nil => exact cut_one i c
  | cons A L ih =>
    have rest : ∀ B ∈ L, Local i B := fun B hb => hL B (by simp [hb])
    rw [List.prod_cons, cut_mul c (hL A (by simp)) (local_list i L rest), ih rest,
      List.map_cons, List.prod_cons]

theorem local_omit (i : Fin (u+1)) (f : Fin (u+1) → Full)
    (hf : ∀ j, Local i (f (i.succAbove j))) : Local i (omitBit i f) := by
  refine local_list i _ fun A ha => ?_
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact hf j

theorem cut_omit (i : Fin (u+1)) (c : Bool) (f : Fin (u+1) → Full)
    (hf : ∀ j, Local i (f (i.succAbove j))) :
    cut i c (omitBit i f) = prodBits (fun j => cut i c (f (i.succAbove j))) := by
  unfold omitBit prodBits
  rw [cut_list, List.map_ofFn]
  · rfl
  · intro A ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hf j

theorem local_baseRest (h S J : ℕ) (i : Fin (u+1)) (a v : Fin (u+1) → K) :
    Local i (baseRest h S J i a v) := by
  refine local_omit i _ fun j => ?_
  exact (Local.one i).add ((local_bit _ (Fin.succAbove_ne i j)).smul _)

theorem cut_baseRest (h S J : ℕ) (i : Fin (u+1)) (c : Bool) (a v : Fin (u+1) → K) :
    cut i c (baseRest h S J i a v) =
      base h S J (a ∘ i.succAbove) (v ∘ i.succAbove) := by
  rw [baseRest,cut_omit]
  · simp only [base, baseBit, Function.comp_apply, cut_add, cut_one, cut_smul, cut_bit]
  · intro j
    exact (Local.one i).add ((local_bit _ (Fin.succAbove_ne i j)).smul _)

theorem local_gaugeRest (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h)
    (p : Fin (u+1) → K) : Local i (gaugeRest S J i g p) := by
  refine local_omit i _ fun j => ?_
  exact (Local.one i).add ((local_bit _ (Fin.succAbove_ne i j)).smul _)

theorem cut_gaugeRest (S J : ℕ) (i : Fin (u+1)) (c : Bool) (g : Fin (u+1) → Fin h)
    (p : Fin (u+1) → K) :
    cut i c (gaugeRest S J i g p) =
      gauge S J (g ∘ i.succAbove) (p ∘ i.succAbove) := by
  rw [gaugeRest,cut_omit]
  · simp only [gauge, gaugeBit, Function.comp_apply, cut_add, cut_one, cut_smul, cut_bit]
  · intro j
    exact (Local.one i).add ((local_bit _ (Fin.succAbove_ne i j)).smul _)

theorem local_shiftBits (S J : ℕ) (i : Fin (u+1)) (w : Fin h → K) :
    Local i (shiftBits (u+1) S J w) := local_aux i _

theorem cut_shiftBits (S J : ℕ) (i : Fin (u+1)) (c : Bool) (w : Fin h → K) :
    cut i c (shiftBits (u+1) S J w) = shiftBits u S J w := cut_aux i c _

theorem local_kernelRest (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h)
    (a p v : Fin (u+1) → K) (w : Fin h → K) :
    Local i (kernelRest S J i g a p v w) :=
  (((local_baseRest h S J i a v).mul (local_gaugeRest S J i g p)).mul
    (local_shiftBits S J i w)).mul (local_gaugeRest S J i g (-p))

theorem cut_kernelRest (S J : ℕ) (i : Fin (u+1)) (c : Bool) (g : Fin (u+1) → Fin h)
    (a p v : Fin (u+1) → K) (w : Fin h → K) :
    cut i c (kernelRest S J i g a p v w) =
      kernel S J (g ∘ i.succAbove) (a ∘ i.succAbove) (p ∘ i.succAbove)
        (v ∘ i.succAbove) w := by
  have ha := local_baseRest h S J i a v
  have hp := local_gaugeRest S J i g p
  have hw := local_shiftBits S J i w
  have hn := local_gaugeRest S J i g (-p)
  rw [kernelRest, cut_mul c ((ha.mul hp).mul hw) hn, cut_mul c (ha.mul hp) hw,
    cut_mul c ha hp, cut_baseRest, cut_gaugeRest, cut_shiftBits, cut_gaugeRest]
  rfl


/-- Forget the selected bit without changing the shell exponent. -/
def dropBit (i : Fin (u+1)) (x : Long) : Short :=
  (x.1 ∘ i.succAbove,x.2)

theorem ins_dropBit (i : Fin (u+1)) (x : Long) :
    ins i (x.1 i) (dropBit i x) = x :=
  Prod.ext (Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩) rfl

theorem dropBit_ins (i : Fin (u+1)) (c : Bool) (x : Short) :
    dropBit i (ins i c x) = x :=
  Prod.ext (Fin.insertNth_comp_succAbove i c x.1) rfl

variable {P F : Type}

/-- A constant tag merger is unchanged by the bit split. The two colors
have the same smaller matrices, and both cross terms vanish. -/
theorem merge_ins_kernelRest (S J : ℕ) (i : Fin (u+1)) (c d : Bool)
    (U : Matrix P F K) (g : Fin (u+1) → Fin h) (a p : Fin (u+1) → K)
    (v : P → Fin (u+1) → K) (w : P → Fin h → K)
    (x : P × Slot u h S J) (y : F × Slot u h S J) :
    merge U (fun r => kernelRest S J i g a p (v r) (w r))
        (x.1, ins i c x.2) (y.1, ins i d y.2) =
      if c = d then
        merge U (fun r => kernel S J (g ∘ i.succAbove) (a ∘ i.succAbove)
          (p ∘ i.succAbove) (v r ∘ i.succAbove) (w r)) x y
      else 0 := by
  split
  next e =>
    subst d
    have hcut := cut_kernelRest S J i c g a p (v x.1) (w x.1)
    exact congrArg (fun A => U x.1 y.1 * A x.2 y.2) hcut
  next ne =>
    have nd : (ins i c x.2).1 i ≠ (ins i d y.2).1 i := by
      rw [ins_bit,ins_bit]
      exact ne
    have hz := local_kernelRest S J i g a p (v x.1) (w x.1) _ _ nd
    exact (congrArg (U x.1 y.1 * ·) hz).trans (mul_zero _)

theorem merge_drop_kernelRest (S J : ℕ) (i : Fin (u+1))
    (U : Matrix P F K) (g : Fin (u+1) → Fin h) (a p : Fin (u+1) → K)
    (v : P → Fin (u+1) → K) (w : P → Fin h → K)
    (x : P × Slot (u+1) h S J) (y : F × Slot (u+1) h S J) :
    merge U (fun r => kernelRest S J i g a p (v r) (w r)) x y =
      if x.2.1 i = y.2.1 i then
        merge U (fun r => kernel S J (g ∘ i.succAbove) (a ∘ i.succAbove)
          (p ∘ i.succAbove) (v r ∘ i.succAbove) (w r))
          (x.1, dropBit i x.2) (y.1, dropBit i y.2)
      else 0 := by
  have ht := merge_ins_kernelRest S J i (x.2.1 i) (y.2.1 i) U g a p v w
    (x.1, dropBit i x.2) (y.1, dropBit i y.2)
  simpa only [ins_dropBit, Prod.mk.eta] using ht

end
end Sudoku.Frontier.SimplexTaperPacket
