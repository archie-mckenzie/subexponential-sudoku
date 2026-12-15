import Sudoku.Offset.SimplexCallNode
import Sudoku.Offset.SimplexCallLeaf
import Sudoku.Offset.SimplexResidueSpecialize

/-! A costed recursive evaluator. The depth index runs downwards while
each interpolation step consumes one of the remaining bits. -/
namespace Sudoku.Frontier.SimplexResidue
open SimplexCall Finset SimplexTaperPacket SimplexSize SimplexRate SimplexJets
open scoped Classical
noncomputable section

variable {W : Pool} {P F : Type} [Fintype P] [Fintype F] {c k n b₀ s b : ℕ}

def terminal (σ : Schedule W P F c k n b₀) : Drive b W P F c k n b₀ 0 := by
  intro K _ φ I A B _ _ _ _ _ _ v hv route d _ t M N wa wb _ _
  let ans := SimplexCallLeaf.run route.active t M N
  have spec := SimplexCallLeaf.run_spec route.active t M N
  refine ⟨ans.1,ans.2,spec.1,spec.2.trans ?_⟩
  have hi : Fintype.card I ≤ n := by
    rw [Fintype.card_congr route.col, σ.total, Fintype.card_prod, Fintype.card_prod F, slot_card, slot_card]
    have hx : v ≤ u k := by omega
    gcongr
  have hb := σ.leaf route.active (by rw [route.active_card,hv,Nat.add_zero])
  refine le_trans ?_ (hb.trans (SimplexBorderRun.base_le _ _ _ _ _ _ _ _))
  unfold room at wa wb
  rw [Nat.sub_zero] at wa wb
  gcongr

variable [DecidableEq P] [DecidableEq F]

set_option maxHeartbeats 1000000 in
def step (σ : Schedule W P F c k n b₀) (hs : s < depth k)
    (down : Drive b W P F c k n b₀ s) : Drive b W P F c k n b₀ (s+1) := by
  intro K _ φ I A B _ _ _ _ _ _ v hv rt d hg t M N wa wb hm hn
  cases v with
  | zero => omega
  | succ v =>
    have lev : Level c k n s (v+1) P F :=
      ⟨σ.toLarge,hs,hv,σ.total,σ.pos,σ.pack⟩
    let H := order c k n s
    let z := motion φ d
    let w := slide φ d k
    let t' := fun i x => Polynomial.C (t i x)
    let M' := deform rt d k z w M
    let N' := deform rt d k z w N
    let f := join rt.active t' M' N'
    have hk := σ.toLarge.kpos
    have hsmall : f.natDegree < (v+1) * H := by
      have hw : ∀ p j, (w p j).natDegree ≤ R k*r k :=
        fun p j => (slide_spec φ d lev.hv hk p j).1.trans (Nat.mul_le_mul_left _ (hg j))
      have hd : Fintype.card I = m k n s := (Fintype.card_congr rt.col).trans lev.size.symm
      have hh : k ≤ R k*r k := Nat.le_mul_of_pos_right _ (by unfold r; omega)
      refine (join_degree rt d k z w t M N hk hh (motion_deg φ d) hw
        (fun _ e => lev.minor (e.trans hd.le))).trans_lt ?_
      rw [← two_mul]
      exact lev.order_lt
    have origin : f.eval 0 = join rt.active t M N :=
      join_zero t hm hn z w (motion_zero φ d) (fun p j => (slide_spec φ d lev.hv hk p j).2.1)
    let atNode (i : Fin (v+1)) :
        Paid (SimplexResidue.atPoint K H i f) (nodeWork A B P F c k n b₀ s (v+1)) := by
      let ans := node lev (down (SimplexResidue.extend φ H)) rt (dataAt φ d k H i) hg
        (fun x y => algebraMap K (Jet K H) (t x y))
        (matrixAt φ rt d k H i M) (matrixAt φ rt d k H i N) wa wb
        (matrixAt_fit φ d k H i hm) (matrixAt_fit φ d k H i hn)
        i (eps K H) (eps_pow K H) (dataAt_first φ d k H i lev.hv)
        (dataAt_flat φ d k H i lev.hv hk)
      exact ans.cast (joinAt φ rt d k H i t M N).symm le_rfl
    let ans := SimplexResidue.recover φ (f := fun i : Fin (v+1) => SimplexResidue.atPoint K H i f) b₀ atNode
    exact ans.cast ((SimplexResidue.reconstruct_eq φ lev.hv H f hsmall).trans origin)
      (SimplexBorderRun.budget A B c k n b₀ (early c k n) (late k n) s (cost k)
        hk lev.hpos lev.he lev.hl (v+1) lev.hv)

def run (b : ℕ) (σ : Schedule W P F c k n b₀) :
    ∀ s, s ≤ depth k → Drive b W P F c k n b₀ s
  | 0, _ => terminal σ
  | s+1, hs => step σ hs (run b σ s (Nat.le_of_succ_le hs))

def execute : Executor := fun b σ => run b σ _ le_rfl

end
end Sudoku.Frontier.SimplexResidue
