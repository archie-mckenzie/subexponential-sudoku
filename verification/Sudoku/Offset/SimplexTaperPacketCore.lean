import Sudoku.Offset.SimplexTaperPacket

/-! The displacement-independent top edge of a whole word packet. -/
namespace Sudoku.Frontier.SimplexTaperPacket
open scoped Kronecker
open SimplexTaperShellPoly SimplexTaperSize
open SimplexTaperKernel (defect)
noncomputable section
variable {u h S J : ℕ} {K : Type} [CommRing K]

def bitLift (K : Type) [CommRing K] (h S J : ℕ) (i : Fin u) :=
  bit K i ⊗ₖ (1 : Matrix (Key h S J) (Key h S J) K)

def variableLift (K : Type) [CommRing K] (u S J : ℕ) (k : Fin h) :=
  (1 : Matrix (Word u) (Word u) K) ⊗ₖ mult K S J k

def edgeDefect (S J : ℕ) (i : Fin u) (k : Fin h) (w : Fin h → K) :=
  bit K i ⊗ₖ defect (mult K S J k) (SimplexTaperShellPoly.trans S J w) (w k)

def lateCore (S J : ℕ) (i : Fin u) (w : Fin h → K) :=
  bit K i ⊗ₖ SimplexTaperShellPoly.trans S J w

theorem edge_support (i : Fin u) (k : Fin h) (w : Fin h → K)
    (a b : Slot u h S J) (ha : weight a.2.val none ≠ 0) (hb : weight b.2.val none ≠ J) :
    edgeDefect S J i k w b a = 0 := by
  change bit K i b.1 a.1 * defect _ _ _ b.2 a.2 = 0
  rw [vanish k w a.2 b.2 ha hb,mul_zero]

theorem change_var (S J : ℕ) (i : Fin u) (k : Fin h) (v : K) (w : Fin h → K) :
    bitLift K h S J i * defect (variableLift K u S J k) (shiftBits u S J w) v =
      edgeDefect S J i k w + (v - w k) • lateCore S J i w := by
  simp only [bitLift,variableLift,shiftBits,defect,mul_add,mul_sub,Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul,mul_one,one_mul]
  ext ⟨b,y⟩ ⟨a,x⟩
  simp only [edgeDefect,lateCore,Matrix.kronecker_apply,Matrix.add_apply,Matrix.sub_apply,
    defect,Matrix.smul_apply,smul_eq_mul]
  ring

theorem node_core (S J : ℕ) (i : Fin u) (k : Fin h) (a p v : K) (w : Fin h → K)
    (R : ℕ) (hp : p = a - a^R) :
    baseBit h S J i (a*v) * gaugeBit S J i k p * shiftBits u S J w *
      gaugeBit S J i k (-p) =
    shiftBits u S J w + p • edgeDefect S J i k w +
      (a^R * v + p * (v - w k)) • lateCore S J i w := by
  let N := bitLift K h S J i
  let X := variableLift K u S J k
  let T := shiftBits u S J w
  have sq : N * N = 0 := by
    simp only [N,bitLift,← Matrix.mul_kronecker_mul,bit_sq,Matrix.zero_kronecker]
  have nx : N * X = X * N := by
    simp only [N,X,bitLift,variableLift,← Matrix.mul_kronecker_mul,mul_one,one_mul]
  have nt : N * T = T * N := by
    simp only [N,T,bitLift,shiftBits,← Matrix.mul_kronecker_mul,mul_one,one_mul]
  have g (t : K) : gaugeBit S J i k t = 1 + t • (N * X) := by
    simp only [N,X,bitLift,variableLift,← Matrix.mul_kronecker_mul,mul_one,one_mul,gaugeBit]
  have hnode := SimplexTaperKernel.node N X T a v R sq nx nt
  dsimp only at hnode
  rw [← hp] at hnode
  have late : N * T = lateCore S J i w := by
    simp only [N,T,bitLift,shiftBits,← Matrix.mul_kronecker_mul,mul_one,one_mul,lateCore]
  have edge : N * defect X T v = _ := change_var S J i k v w
  rw [g,g,neg_smul,← sub_eq_add_neg]
  change (1 + (a*v) • N) * (1 + p • (N*X)) * T * (1 - p • (N*X)) = _
  rw [hnode,edge,late,smul_add,← mul_smul,add_smul]
  unfold T
  abel

private theorem pair_commute {A : Type} [Fintype A] [DecidableEq A]
    (t s : K) {N M : Matrix A A K} (eq : N * M = M * N) :
    Commute (1 + t • N) (1 + s • M) := by
  show (1 + t • N) * (1 + s • M) = (1 + s • M) * (1 + t • N)
  simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
    ← mul_smul,eq,mul_comm t s]
  abel

theorem base_commute (h S J : ℕ) (i j : Fin u) (t s : K) :
    Commute (baseBit h S J i t) (baseBit h S J j s) := by
  apply pair_commute
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,bit_commute K i j]

theorem gauge_commute (S J : ℕ) (i j : Fin u) (k l : Fin h) (t s : K) :
    Commute (gaugeBit S J i k t) (gaugeBit S J j l s) := by
  apply pair_commute
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,bit_commute K i j,
    (SimplexTaperShellLaws.commute S J k l).eq]

theorem base_gauge_commute (S J : ℕ) (i j : Fin u) (l : Fin h) (t s : K) :
    Commute (baseBit h S J i t) (gaugeBit S J j l s) := by
  apply pair_commute
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,bit_commute K i j,
    mul_one,one_mul]

end
end Sudoku.Frontier.SimplexTaperPacket
