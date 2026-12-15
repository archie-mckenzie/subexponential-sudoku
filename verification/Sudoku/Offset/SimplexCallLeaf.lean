import Sudoku.Offset.SimplexJetDet
import Sudoku.Offset.SimplexCallLive

/-! A direct leaf evaluation. Enumerate only assignments to the remaining
sites. Read the two filled matrices once, then take their determinants
by elimination in truncated arrays. -/
namespace Sudoku.Frontier.SimplexCallLeaf
open SimplexCall Finset
open scoped Classical
noncomputable section

variable {W : Pool} {K I A B : Type} [CommRing K]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev Choices (W : Pool) (s : Finset W.X) := ∀ x : ↥s, W.OptionAt x.val

variable (s : Finset W.X) (t : ∀ x, W.OptionAt x → K)
  (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
  (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)

/-- Charge one read per matrix entry, a scan of the site array for
defaults, one weight lookup and multiplication per active site, then
two multiplications and an addition to the accumulator. -/
def term (a : Choices W s) : K × ℕ :=
  let x := ((liveEquiv W s).symm a).val
  let L := SimplexJetDet.run (M x)
  let R := SimplexJetDet.run (N x)
  (weight s t x * L.1 * R.1,
    Fintype.card W.X + 2*s.card +
    (Fintype.card (I ⊕ A))^2 + (Fintype.card (I ⊕ B))^2 +
    L.2 + R.2 + 3)

def run : K × ℕ := ∑ a : Choices W s, term s t M N a

theorem term_value (a : Choices W s) :
    let x := ((liveEquiv W s).symm a).val
    (term s t M N a).1 = weight s t x * (M x).det * (N x).det := by
  intro x
  unfold term
  dsimp only
  rw [(SimplexJetDet.run_spec _).1, (SimplexJetDet.run_spec _).1]

theorem term_bound (a : Choices W s) :
    (term s t M N a).2 ≤ 80 * (Fintype.card I + Fintype.card A + Fintype.card B +
      Fintype.card W.X + 1)^5 := by
  let x := ((liveEquiv W s).symm a).val
  let d := Fintype.card I + Fintype.card A + Fintype.card B + Fintype.card W.X + 1
  have h : 0 < d := Nat.succ_pos _
  have hx : Fintype.card W.X ≤ d^5 :=
    (show Fintype.card W.X ≤ d by unfold d; omega).trans (Nat.le_self_pow (by decide) _)
  have hs : s.card ≤ d^5 := (card_le_univ _).trans hx
  have l : Fintype.card (I ⊕ A) + 1 ≤ d := by rw [Fintype.card_sum]; unfold d; omega
  have r : Fintype.card (I ⊕ B) + 1 ≤ d := by rw [Fintype.card_sum]; unfold d; omega
  have l2 : Fintype.card (I ⊕ A)^2 ≤ d^5 :=
    (Nat.pow_le_pow_left (by omega : Fintype.card (I ⊕ A) ≤ d) _).trans
      (Nat.pow_le_pow_right h (by decide))
  have r2 : Fintype.card (I ⊕ B)^2 ≤ d^5 :=
    (Nat.pow_le_pow_left (by omega : Fintype.card (I ⊕ B) ≤ d) _).trans
      (Nat.pow_le_pow_right h (by decide))
  have l5 : (SimplexJetDet.run (M x)).2 ≤ 32*d^5 :=
    (SimplexJetDet.run_spec (M x)).2.trans (by gcongr)
  have r5 : (SimplexJetDet.run (N x)).2 ≤ 32*d^5 :=
    (SimplexJetDet.run_spec (N x)).2.trans (by gcongr)
  have hp : 0 < d^5 := by positivity
  change Fintype.card W.X + 2*s.card + (Fintype.card (I ⊕ A))^2 + (Fintype.card (I ⊕ B))^2 +
    (SimplexJetDet.run (M x)).2 + (SimplexJetDet.run (N x)).2 + 3 ≤ 80*d^5
  omega

theorem run_spec :
    (run s t M N).1 = SimplexCall.join s t M N ∧
    (run s t M N).2 ≤ (live W s).card * (80 * (Fintype.card I + Fintype.card A +
      Fintype.card B + Fintype.card W.X + 1)^5) := by
  constructor
  · rw [run, Prod.fst_sum]
    let f (a : Pick W) := weight s t a * (M a).det * (N a).det
    calc
      _ = ∑ a : Choices W s, f ((liveEquiv W s).symm a).val :=
        sum_congr rfl (fun a _ => term_value s t M N a)
      _ = ∑ a : ↥(live W s), f a.val :=
        Equiv.sum_comp (liveEquiv W s).symm (fun a => f a.val)
      _ = _ := sum_attach (live W s) f
  · rw [run, Prod.snd_sum]
    apply le_trans (sum_le_sum (s := univ) (fun a _ => term_bound s t M N a))
    rw [sum_const, smul_eq_mul, card_univ,
      ← Fintype.card_congr (liveEquiv W s), Fintype.card_coe]

end
end Sudoku.Frontier.SimplexCallLeaf
