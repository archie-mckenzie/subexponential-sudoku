import Sudoku.Offset.SimplexCallRootBase
import Sudoku.Offset.OffsetPrePick
import Sudoku.Offset.OffsetVec

/-! Number the cells owned by one site in band, row and column order. The
single-site candidate space has exactly one digit per owned cell. -/
namespace Sudoku.Frontier.OffsetCatalog
open Offset OffsetPre InputIndices SimplexBandCatalog
open SimplexTaperPacket (Word)
open DigitMask (blank)
open scoped Classical
noncomputable section

variable {b u : ℕ}

structure Site (b u : ℕ) where
  lab : Fin b → Word u
  x : Word u
  r : Fin (2^u)
  enough : 2^u ≤ b
  cyclic : ∀ i, lab i = x ↔ i.val % (2^u) = r.val

namespace Site
variable (s : Site b u)

def bands := (b - 1 - s.r.val) / (2^u) + 1

theorem bands_le : s.bands ≤ b / 2^u + 1 :=
  Nat.succ_le_succ (Nat.div_le_div_right (by omega))

theorem r_lt : s.r.val < b := s.r.isLt.trans_le s.enough

def row (j : Fin s.bands) : Fin b :=
  ⟨s.r.val + 2^u * j.val, by
    have hj : j.val ≤ (b-1-s.r.val)/2^u := Nat.lt_succ_iff.mp j.isLt
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^u)).mp hj
    rw [Nat.mul_comm] at h
    have := s.r_lt
    omega⟩

theorem row_lab (j : Fin s.bands) : s.lab (s.row j) = s.x := by
  rw [s.cyclic]
  exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt s.r.isLt)

def index (i : Fin b) (h : s.lab i = s.x) : Fin s.bands :=
  ⟨i.val / 2^u, by
    apply Nat.lt_succ_iff.mpr
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^u)).mpr
    have t := Nat.mod_add_div i.val (2^u)
    rw [(s.cyclic i).mp h] at t
    rw [Nat.mul_comm]
    omega⟩

@[simp] theorem row_index (i : Fin b) (h : s.lab i = s.x) :
    s.row (s.index i h) = i := by
  apply Fin.ext
  change s.r.val + 2^u * (i.val / 2^u) = i.val
  rw [← (s.cyclic i).mp h, Nat.mod_add_div]

def enumerate : Fin s.bands ≃ {i // s.lab i = s.x} where
  toFun j := ⟨s.row j,s.row_lab j⟩
  invFun i := s.index i.val i.property
  left_inv j := by
    apply Fin.ext
    change (s.r.val + 2^u * j.val) / 2^u = j.val
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt s.r.isLt, Nat.zero_add]
  right_inv i := Subtype.ext (s.row_index i.val i.property)

def width := s.bands * b^3

def position : Fin s.bands × (Fin b × Col b) ≃ Fin s.width :=
  ((Equiv.refl _).prodCongr
    (((Equiv.refl _).prodCongr (coordEquiv b)).trans
      (finProdFinEquiv.trans (finCongr (show b * b^2 = b^3 by ring))))).trans finProdFinEquiv

theorem position_val (j : Fin s.bands) (z : Fin b × Col b) :
    (s.position (j,z)).val = ((coordEquiv b z.2).val + b^2*z.1.val) + b^3*j.val := rfl

def span := (b^2)^s.width

def raw (a : Fin s.span) (j : Fin s.bands) : Band b :=
  fun z => (coordEquiv b).symm (finFunctionFinEquiv.symm a (s.position (j,z)))

theorem raw_digit (a : Fin s.span) (j : Fin s.bands) (z : Fin b × Col b) :
    (coordEquiv b (s.raw a j z)).val =
      a.val / (b^2)^(s.position (j,z)).val % b^2 := by
  rw [raw,Equiv.apply_symm_apply]
  rfl

abbrev Options (w : Bits) :=
  Bundle (blank b) ∅ ∅ (start b w ∩ Finset.univ) s.lab s.x

def payload (w : Bits) (a : s.Options w) (p : Fin s.bands × (Fin b × Col b)) : Fin (b^2) :=
  coordEquiv b ((a (s.enumerate p.1)).val p.2)

def pack (w : Bits) (a : s.Options w) : Fin s.span :=
  finFunctionFinEquiv fun p => s.payload w a (s.position.symm p)

@[simp] theorem raw_pack {w : Bits} (a : s.Options w) (j : Fin s.bands) :
    s.raw (s.pack w a) j = (a (s.enumerate j)).val := by
  funext z
  rw [raw,pack,Equiv.symm_apply_apply,Equiv.symm_apply_apply,payload,Equiv.symm_apply_apply]

def key (w : Bits) : s.Options w ↪ Fin s.span where
  toFun := s.pack w
  inj' := by
    intro a a' he
    funext i
    obtain ⟨j,rfl⟩ := s.enumerate.surjective i
    apply Subtype.ext
    rw [← s.raw_pack,← s.raw_pack,he]

theorem pack_raw {w : Bits} {a : Fin s.span} (z : s.Options w)
    (e : ∀ j, (z (s.enumerate j)).val = s.raw a j) :
    s.pack w z = a := by
  apply finFunctionFinEquiv.symm.injective
  funext p
  obtain ⟨⟨j,z'⟩,rfl⟩ := s.position.surjective p
  rw [pack,Equiv.symm_apply_apply,Equiv.symm_apply_apply,payload,e,raw,Equiv.apply_symm_apply]

theorem key_iff (w : Bits) (a : Fin s.span) :
    a ∈ Set.range (s.key w) ↔
      ∀ j, valid (blank b) ∅ ∅ (start b w) (s.row j) (s.raw a j) := by
  change (∃ z : s.Options w, s.pack w z = a) ↔ _
  constructor
  · rintro ⟨z,rfl⟩ j
    rw [s.raw_pack]
    have hv : valid (blank b) ∅ ∅ (start b w ∩ Finset.univ) (s.row j)
        (z (s.enumerate j)).val := (z (s.enumerate j)).property
    exact (congrArg (fun E => valid (blank b) ∅ ∅ E (s.row j)
      (z (s.enumerate j)).val) (Finset.inter_univ _)).mp hv
  · intro h
    let y : s.Options w := fun i =>
      ⟨s.raw a (s.enumerate.symm i),by
        rw [Finset.inter_univ]
        have hv : valid (blank b) ∅ ∅ (start b w)
            (s.enumerate (s.enumerate.symm i)).val (s.raw a (s.enumerate.symm i)) :=
          h (s.enumerate.symm i)
        rwa [s.enumerate.apply_symm_apply] at hv⟩
    refine ⟨y,s.pack_raw y ?_⟩
    intro j
    change s.raw a (s.enumerate.symm (s.enumerate j)) = _
    rw [Equiv.symm_apply_apply]

theorem read_digit (w : Bits) (a : s.Options w) (c : Cell b)
    (hc : s.lab c.1.1 = s.x) :
    (coordEquiv b (value s.x a c hc)).val =
      (s.key w a).val / (b^2)^((coordEquiv b c.2).val + b^2*c.1.2.val + b^3*(c.1.1.val / 2^u)) % b^2 := by
  let i : {i // s.lab i = s.x} := ⟨c.1.1,hc⟩
  have he := s.raw_digit (s.pack w a) (s.enumerate.symm i) (c.1.2,c.2)
  rw [s.raw_pack,Equiv.apply_symm_apply,position_val] at he
  exact he
end Site
end
end Sudoku.Frontier.OffsetCatalog
