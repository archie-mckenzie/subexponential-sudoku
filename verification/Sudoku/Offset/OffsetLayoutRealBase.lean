import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetTest
import Sudoku.Offset.SimplexOffsetScan

/-! Arithmetic target and slot order. Each output entry has two unary
fields. The program tests every slot and takes the first passing entry,
or a fixed seed when there are no such entries. -/
namespace Sudoku.Frontier.Offset.Layout.Real
open Finset SimplexOffsetScan
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}

theorem enter (hn : Fast B x (fun i => unary (n i))) :
    Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => pair (x j.1) (unary j.2.val)) := by
  let I := Σ i, Fin (n i)
  have len : Small (fun j : I => B j.1) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex (fun j : I => j.1)).mono (fun j => j.2.isLt.le)
  exact Fast.refl ((hn.1.reindex (fun j : I => j.1)).pair len)

section Order
variable {t z d : ℕ}
def code (p : Fin z × Fin d) : Bits := pair (unary p.1.val) (unary p.2.val)
def table (f : Fin t → Fin z × Fin d) : Bits := vec t (fun j => code (f j))
def cells (t j : ℕ) := ((List.finRange t).take j).reverse
def positions (z d : ℕ) : List (Fin z × Fin d) :=
  (List.finRange (z*d)).map finProdFinEquiv.symm
def seed (pos : 0 < z*d) : Fin z × Fin d :=
  (⟨0,Nat.pos_of_mul_pos_right pos⟩, ⟨0,Nat.pos_of_mul_pos_left pos⟩)

theorem positions_mem (p : Fin z × Fin d) : p ∈ positions z d :=
  List.mem_map.mpr ⟨finProdFinEquiv p, List.mem_finRange _, (finProdFinEquiv).symm_apply_apply _⟩

theorem cells_step (a : Fin t) : cells t (a.val+1) = a :: cells t a.val := by
  have h : a.val < (List.finRange t).length := by simp
  simp only [cells,List.take_succ_eq_append_getElem h,List.reverse_append,
    List.getElem_finRange,List.reverse_singleton,List.singleton_append]
  rfl

theorem cells_set (t j : ℕ) :
    (cells t j).toFinset = univ.filter (fun a : Fin t => a.val < j) := by
  ext a
  simp only [List.mem_toFinset,cells,List.mem_reverse,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := List.getElem_of_mem h
    rw [List.getElem_take,List.getElem_finRange] at he
    have hkj : k < j := lt_of_lt_of_le hk (List.length_take_le _ _)
    exact he ▸ hkj
  · intro hj
    have h : a.val < ((List.finRange t).take j).length := by simp [hj]
    exact List.mem_iff_getElem.mpr ⟨a.val,h,by simp⟩

theorem code_inj : Function.Injective (code (z := z) (d := d)) := by
  intro p q e
  have fst := congrArg (fun s : Bits => (fstExpr.eval (fun _ => s)).length) e
  have snd := congrArg (fun s : Bits => (sndExpr.eval (fun _ => s)).length) e
  simp only [code,fst_eval,snd_eval,unary_length] at fst snd
  exact Prod.ext (Fin.ext fst) (Fin.ext snd)

private theorem choose_head (test : Fin z × Fin d → Bool) (p : Fin z × Fin d)
    (l : List (Fin z × Fin d)) :
    fstExpr.eval (fun _ => (l.flatMap fun a => if test a then pair (code a) [] else [])
      ++ pair (code p) []) = code (first test p l).1 := by
  induction l with
  | nil => simp [first]
  | cons a l ih =>
    rw [List.flatMap_cons,first]
    by_cases h : test a = true
    · rw [ite_eq_left h, ite_eq_left h]
      have append (x y : Bits) : pair x [] ++ y = pair x y := by simp [pair]
      rw [List.append_assoc,append]
      exact fst_eval _ _
    · rw [ite_eq_right h, ite_eq_right h,List.nil_append]
      exact ih
end Order

variable {z d : ι → ℕ}
theorem pick (ok : ∀ i, Fin (z i) × Fin (d i) → Bool)
    (slots : ∀ i, 0 < z i * d i)
    (hz : Fast B x (fun i => unary (z i))) (hd : Fast B x (fun i => unary (d i)))
    (ho : Fast (fun j : Σ i, Fin (z i * d i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => [ok j.1 (finProdFinEquiv.symm j.2)])) :
    Fast B x (fun i => code (first (ok i) (seed (slots i)) (positions (z i) (d i))).1) := by
  let I := Σ i, Fin (z i * d i)
  let P (i : ι) (j : Fin (z i * d i)) : Fin (z i) × Fin (d i) := finProdFinEquiv.symm j
  have gate := enter (hz.mul hd)
  have divisor := gate.fst.trans (hd.reindex (fun j : I => j.1))
  have addr : Fast (fun j : I => B j.1) (fun j => pair (x j.1) (unary j.2.val))
      (fun j => code (P j.1 j.2)) := (gate.snd.div divisor).pair (gate.snd.mod divisor)
  have tape := Fast.tabFin
    (fun i j => if ok i (P i j) then pair (code (P i j)) [] else [])
    (hz.mul hd) (ho.cond (addr.pair (Fast.const ho.1 [])) (Fast.const ho.1 []))
  have endWord := Fast.const hz.1 (pair (pair [] []) [])
  apply ((tape.cat endWord).expr fstExpr).congr
  intro i
  simpa only [positions,List.flatMap_map,Function.comp_def,P,seed,code,unary,List.replicate_zero]
    using choose_head (ok i) (seed (slots i)) (positions (z i) (d i))
end Sudoku.Frontier.Offset.Layout.Real
