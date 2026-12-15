import Sudoku.Offset.SimplexTaperPacketCore
import Sudoku.Offset.SimplexTaperPacketProd
import Sudoku.Offset.SimplexTaperPacketMerge

/-! The packet deformation split into a local term, shared early
directions, and one high-order part on the merged columns. -/
namespace Sudoku.Frontier.SimplexTaperPacket
noncomputable section
variable {u h S J : ℕ} {K P F : Type} [CommRing K]

theorem base_right (h S J : ℕ) (i : Fin (u+1)) (a v : Fin (u+1) → K) :
    base h S J a v = baseRest h S J i a v * baseBit h S J i (a i * v i) :=
  prodBits_right i _ fun j k => base_commute h S J j k _ _

theorem gauge_right (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h) (p : Fin (u+1) → K) :
    gauge S J g p = gaugeRest S J i g p * gaugeBit S J i (g i) (p i) :=
  prodBits_right i _ fun j k => gauge_commute S J j k _ _ _ _

theorem gauge_left (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h) (p : Fin (u+1) → K) :
    gauge S J g p = gaugeBit S J i (g i) (p i) * gaugeRest S J i g p :=
  prodBits_left i _ fun j k => gauge_commute S J j k _ _ _ _

theorem commute_gaugeRest (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h)
    (p : Fin (u+1) → K) (t : K) :
    Commute (baseBit h S J i t) (gaugeRest S J i g p) :=
  commute_prodBits _ _ fun j => base_gauge_commute S J i (i.succAbove j) _ _ _

private theorem regroup {A : Type} [Monoid A] (B N X F T G Z : A) (hx : Commute N X) :
    B * N * (X * F) * T * (G * Z) = B * X * (N * F * T * G) * Z := by
  simp only [mul_assoc]
  rw [← mul_assoc N X _,hx.eq,mul_assoc]

theorem split (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h)
    (a p v : Fin (u+1) → K) (w : Fin h → K) (R : ℕ) (hp : p i = a i - (a i)^R) :
    let L := baseRest h S J i a v * gaugeRest S J i g p
    let Z := gaugeRest S J i g (-p)
    kernel S J g a p v w = kernelRest S J i g a p v w +
      p i • (L * edgeDefect S J i (g i) w * Z) +
      ((a i)^R * v i + p i * (v i - w (g i))) • (L * lateCore S J i w * Z) := by
  dsimp only
  rw [kernel,base_right h S J i,gauge_right S J i,gauge_left S J i g (-p),Pi.neg_apply,
    regroup _ _ _ _ _ _ _ (commute_gaugeRest S J i g p (a i * v i)),
    node_core S J i (g i) (a i) (p i) (v i) w R hp]
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,kernelRest]

variable [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]

theorem merge_split (S J : ℕ) (i : Fin (u+1)) (U : Matrix P F K) (g : Fin (u+1) → Fin h)
    (a p : Fin (u+1) → K) (v : P → Fin (u+1) → K) (w : P → Fin h → K)
    (R : ℕ) (hp : p i = a i - (a i)^R)
    (d : K) (ha : d ∣ (a i)^R) (hw : ∀ z, d ∣ v z i - w z (g i)) :
    ∃ (A : Matrix (P × Slot (u+1) h S J) (EarlyDir P F (u+1) h S J) K)
      (B : Matrix (EarlyDir P F (u+1) h S J) (F × Slot (u+1) h S J) K)
      (C : Matrix (P × Slot (u+1) h S J) (F × Slot (u+1) h S J) K),
      merge U (fun z => kernel S J g a p (v z) (w z)) =
        merge U (fun z => kernelRest S J i g a p (v z) (w z)) + p i • (A * B) + d • C := by
  let L (z : P) := baseRest h S J i a (v z) * gaugeRest S J i g p
  let D (z : P) := edgeDefect S J i (g i) (w z)
  let Z := gaugeRest S J i g (-p)
  have hd (z : P) : d ∣ (a i)^R * v z i + p i * (v z i - w z (g i)) :=
    dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right (hw z) _)
  choose c eq using hd
  refine ⟨Matrix.of (earlyLeft U L D), Matrix.of (earlyRight U D Z),
    merge U (fun z => c z • (L z * lateCore S J i (w z) * Z)), ?_⟩
  ext x y
  have fact := merge_factor U L D Z (fun z => edge_support i (g i) (w z)) x y
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.mul_apply]
  simp only [Matrix.of_apply,← fact]
  simp only [merge, Matrix.of_apply]
  have src := split S J i g a p (v x.1) (w x.1) R hp
  dsimp only at src
  rw [src,eq]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,L,Z,D]
  ring

end
end Sudoku.Frontier.SimplexTaperPacket
