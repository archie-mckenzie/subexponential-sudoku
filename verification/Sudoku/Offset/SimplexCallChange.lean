import Sudoku.Offset.SimplexCallLift
import Sudoku.Offset.SimplexTaperPacketMap

/-! Transport a complete call along a ring homomorphism. This includes
the jets used for children and restoration of the parent at zero. -/
namespace Sudoku.Frontier.SimplexCall
open Matrix Polynomial Finset SimplexTaperPacket
noncomputable section

variable {W : Pool} {K L I A B P F : Type} {u h S J : ℕ}
    [CommRing K] [CommRing L]

def Data.change (d : Data K P F u h) (f : K →+* L) : Data L P F u h where
  U := d.U.map f
  g := d.g
  a := f ∘ d.a
  v := fun t => f ∘ d.v t
  w := fun t => f ∘ d.w t

theorem Data.map_mat (d : Data K P F u h) (f : K →+* L) (S J R : ℕ) :
    (d.mat S J R).map f = (d.change f).mat S J R := by
  have eq : f ∘ (fun i => d.a i - d.a i ^ R) = fun i => f (d.a i) - f (d.a i)^R :=
    funext fun i => by simp
  simp only [Data.mat,Data.change,map_merge,map_kernel,eq]
  rfl

theorem Data.lift_zero (d : Data K P F u h)
    (z : Fin u → K[X]) (w : P → Fin h → K[X])
    (hz : ∀ i, (z i).eval 0 = d.a i) (hw : ∀ t j, (w t j).eval 0 = d.w t j) :
    (d.lift z w).change (evalRingHom 0) = d := by
  have hU : (d.U.map C).map (evalRingHom 0) = d.U := by ext; simp
  have hv : (fun t => evalRingHom 0 ∘ C ∘ d.v t) = d.v := by ext; simp
  have ha : evalRingHom 0 ∘ z = d.a := funext hz
  have hb : (fun t => evalRingHom 0 ∘ w t) = d.w := funext fun t => funext (hw t)
  simp only [Data.change, Data.lift, hU, ha, hv, hb]

variable {r : Route W I P F u h S J} {d : Data K P F u h} {R : ℕ}
  {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K} {N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K}

theorem Fits.change (hm : Fits r d R M) (f : K →+* L) :
    Fits r (d.change f) R (fun a => (M a).map f) where
  row a b i e := by
    funext j
    exact congrArg f (congrFun (hm.row a b i e) j)
  extra a b i := by
    funext j
    exact congrArg f (congrFun (hm.extra a b i) j)
  main a i j := by
    rw [← Data.map_mat]
    exact congrArg f (hm.main a i j)

theorem Fits.deform_zero (hm : Fits r d R M)
    (z : Fin u → K[X]) (w : P → Fin h → K[X])
    (hz : ∀ i, (z i).eval 0 = d.a i) (hw : ∀ t j, (w t j).eval 0 = d.w t j)
    (a : Pick W) : (SimplexCall.deform r d R z w M a).map (evalRingHom 0) = M a := by
  have hf := (hm.deform z w).change (evalRingHom 0)
  rw [d.lift_zero z w hz hw] at hf
  apply Matrix.ext
  intro i j
  cases i <;> cases j
  · exact (hf.main _ _ _).trans (hm.main _ _ _).symm
  all_goals simp [SimplexCall.deform,SimplexCall.update]

variable [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B]

theorem map_join (f : K →+* L) (s : Finset W.X) (t : ∀ i, W.OptionAt i → K)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K) :
    f (join s t M N) =
      join s (fun i x => f (t i x)) (fun a => (M a).map f) (fun a => (N a).map f) := by
  simp only [join,weight,map_sum,map_mul,map_prod,RingHom.map_det]
  rfl

theorem join_zero (t : ∀ i, W.OptionAt i → K) (hm : Fits r d R M) (hn : Fits r d R N)
    (z : Fin u → K[X]) (w : P → Fin h → K[X])
    (hz : ∀ i, (z i).eval 0 = d.a i) (hw : ∀ t j, (w t j).eval 0 = d.w t j) :
    evalRingHom 0 (join r.active (fun i x => C (t i x))
      (deform r d R z w M) (deform r d R z w N)) =
    join r.active t M N := by
  rw [map_join]
  simp only [hm.deform_zero z w hz hw, hn.deform_zero z w hz hw]
  simp only [coe_evalRingHom,eval_C]

end
end Sudoku.Frontier.SimplexCall
