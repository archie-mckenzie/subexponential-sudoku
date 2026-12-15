import Sudoku.Offset.SimplexTaperPacket
import Sudoku.Offset.SimplexTaperShellDegree

/-! Every packet operation commutes with change of coefficients. -/
namespace Sudoku.Frontier.SimplexTaperPacket

open SimplexTaperShellPoly
noncomputable section

variable {u h S J : ℕ} {K R P F : Type} [CommRing K] [CommRing R]

theorem map_prodBits {I : Type} [Fintype I] [DecidableEq I]
    (f : K →+* R) (A : Fin u → Matrix I I K) :
    (prodBits A).map f = prodBits (fun i => (A i).map f) := by
  change f.mapMatrix (List.ofFn A).prod = _
  rw [map_list_prod, List.map_ofFn]
  rfl

theorem map_baseBit (f : K →+* R) (i : Fin u) (t : K) :
    (baseBit h S J i t).map f = baseBit h S J i (f t) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [baseBit, Matrix.one_apply, bit, apply_ite f]

theorem map_gaugeBit (f : K →+* R) (i : Fin u) (k : Fin h) (t : K) :
    (gaugeBit S J i k t).map f = gaugeBit S J i k (f t) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [gaugeBit, Matrix.one_apply, bit, mult, apply_ite f]

theorem map_shiftBits (f : K →+* R) (w : Fin h → K) :
    (shiftBits u S J w).map f = shiftBits u S J (f ∘ w) := by
  unfold shiftBits
  rw [← SimplexTaperShellDegree.map_trans]
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [Matrix.one_apply, apply_ite f]

theorem map_base (f : K →+* R) (a v : Fin u → K) :
    (base h S J a v).map f = base h S J (f ∘ a) (f ∘ v) := by
  simp only [base, map_prodBits, map_baseBit, map_mul, Function.comp_apply]

theorem map_gauge (f : K →+* R) (g : Fin u → Fin h) (p : Fin u → K) :
    (gauge S J g p).map f = gauge S J g (f ∘ p) := by
  simp only [gauge, map_prodBits, map_gaugeBit, Function.comp_apply]

theorem map_kernel (f : K →+* R) (g : Fin u → Fin h)
    (a p v : Fin u → K) (w : Fin h → K) :
    (kernel S J g a p v w).map f =
    kernel S J g (f ∘ a) (f ∘ p) (f ∘ v) (f ∘ w) := by
  have neg : f ∘ (-p) = -(f ∘ p) := by ext; simp
  simp only [kernel, Matrix.map_mul, map_base, map_gauge, map_shiftBits, neg]

theorem map_kernelRest (f : K →+* R) (i : Fin (u+1)) (g : Fin (u+1) → Fin h)
    (a p v : Fin (u+1) → K) (w : Fin h → K) :
    (kernelRest S J i g a p v w).map f =
    kernelRest S J i g (f ∘ a) (f ∘ p) (f ∘ v) (f ∘ w) := by
  simp only [kernelRest, baseRest, gaugeRest, omitBit, Matrix.map_mul, map_prodBits,
    map_baseBit, map_gaugeBit, map_shiftBits, Function.comp_apply, Pi.neg_apply, map_mul, map_neg]
  rfl

theorem map_merge (f : K →+* R) (U : Matrix P F K)
    (A : P → Matrix (Slot u h S J) (Slot u h S J) K) :
    (merge U A).map f = merge (U.map f) (fun t => (A t).map f) := by
  ext x y
  exact map_mul f _ _

theorem map_merged_kernel (f : K →+* R) (U : Matrix P F K)
    (g : P → Fin u → Fin h) (a p v : P → Fin u → K) (w : P → Fin h → K) :
    (merge U (fun t => kernel S J (g t) (a t) (p t) (v t) (w t))).map f =
    merge (U.map f) (fun t => kernel S J (g t) (f ∘ a t) (f ∘ p t) (f ∘ v t) (f ∘ w t)) := by
  simp only [map_merge, map_kernel]

end
end Sudoku.Frontier.SimplexTaperPacket
