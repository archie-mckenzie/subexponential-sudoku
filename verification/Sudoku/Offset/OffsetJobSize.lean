import Sudoku.Offset.OffsetJob
import Sudoku.Offset.OffsetSizeBudget
import Sudoku.Offset.OffsetTowerRep
import Sudoku.Offset.SimplexSizeTower

/-! Bounds uniform in all reached calls. In particular, the encoding
of a scalar and the representation of the active precision stack have
polynomial length in the same envelope as the input at the root. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall SimplexSize SimplexRate Fintype
noncomputable section

namespace Plan
variable (p : Plan)

theorem axes_bound : u p.k ≤ p.b := by
  have t : 16*u p.k ≤ p.b.log2 := (log_bounds p.ready.1).1
  have := Nat.log2_le_self p.b
  omega

theorem padded_bound : p.n ≤ 9*p.b^4 :=
  M_upper (log_bounds p.ready.1).1 p.sched.toLarge.volume

theorem tag_bound : card p.F ≤ p.n := by
  have t : p.n = card p.F * (2^(u p.k) * V 64 p.k) := by
    have t := p.sched.total
    rw [card_prod p.F,slot_card] at t
    exact t
  rw [t]
  exact Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by positivity) p.sched.toLarge.volume_pos)

theorem code_eq (hs : List ℕ) (z : p.coeff hs) :
    p.code hs z = Tower.rep p.base (fun a => unary a.val) hs z := by
  induction hs with
  | nil => rfl
  | cons n hs ih =>
    rw [Tower.rep_cons]
    change vec n (fun i => p.code hs
      (SimplexJetArrays.pack (H:=n) (K:=p.coeff hs) z i)) = _
    apply congrArg (vec n)
    funext i
    exact ih _

theorem code_size (hs : List ℕ) (z : p.coeff hs) :
    (p.code hs z).length ≤ Tower.overhead hs * (p.modulus+1) := by
  have ne : 0 < p.modulus := Nat.add_pos_left (by decide) _
  let : NeZero p.modulus := ⟨ne.ne'⟩
  rw [code_eq,Tower.rep_eq]
  refine le_trans (Nat.le_succ _) (Tower.tree_size _ _ _ ?_ _ _)
  intro n
  unfold Tower.words
  split
  · rw [unary_length]
    exact (ZMod.val_lt _).le
  exact Nat.zero_le _

end Plan

namespace Job
section Pointwise
variable {s v : ℕ} (a : Job s v)

theorem v_bound : v ≤ u a.p.k := by
  have : 2*depth a.p.k ≤ u a.p.k := a.p.sched.toLarge.depth_room
  have := a.height
  have := a.axes
  omega

theorem original_bound : card a.I ≤ a.p.n := by
  have total : a.p.n = card (a.p.F × SimplexTaperPacket.Slot (u a.p.k)
      (h a.p.k) (S 64 a.p.k) (J a.p.k)) := a.p.sched.total
  rw [card_congr a.route.col,total,card_prod,card_prod a.p.F,slot_card,slot_card]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a.v_bound))

private theorem auxiliary {Y : Type} [Fintype Y] (hy : room 64 a.p.k a.p.n s Y) :
    card Y ≤ 36*a.p.b^6 := by
  have t := a.p.sched.toLarge.depth_width_le (log_bounds a.p.ready.1).1 a.p.padded_bound
  exact hy.trans ((Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans t)

private theorem tower_sq (hs : List ℕ) (hp : ∀ h ∈ hs, 0 < h) :
    Tower.overhead hs ≤ (SimplexJetArrays.towerOps hs)^2 := by
  induction hs with
  | nil => simp [Tower.overhead,SimplexJetArrays.towerOps]
  | cons k hs ih =>
    have pos := hp k List.mem_cons_self
    have conv : 2*k ≤ SimplexJetArrays.convolutionOps k := by
      have t := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin k => 2) (g := fun j => 2 * (j.val+1))
        (fun _ _ => by omega)
      simpa only [SimplexJetArrays.convolutionOps, Finset.sum_const,
        Finset.card_univ, card_fin, smul_eq_mul, Nat.mul_comm k 2] using t
    rw [SimplexJetArrays.towerOps,mul_pow]
    exact Nat.mul_le_mul (show 2*k+2 ≤ (k+SimplexJetArrays.convolutionOps k)^2 by nlinarith)
      (ih fun j hj => hp _ (List.mem_cons_of_mem _ hj))

theorem stack_bound : Tower.overhead a.hs ≤ (Size.T a.p.b)^2 := by
  have l : a.hs.length ≤ depth a.p.k + 2 := by have := a.hlen; omega
  have t := a.p.sched.toLarge.tower (log_bounds a.p.ready.1).1 l a.hmax
  have z : 2^(a.p.b^2) ≤ 2^(a.p.b^3) := Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by have := a.p.ready.1; have := Nat.log2_le_self a.p.b; omega)
      (by decide))
  exact (tower_sq _ a.hpos).trans (Nat.pow_le_pow_left (t.trans (z.trans (Size.cubic_le _))) _)
end Pointwise

variable {ι : Type} {s v : ι → ℕ} (a : ∀ i, Job (s i) (v i))
abbrev costAt (i : ι) := Size.T (a i).p.b

structure Sizes : Prop where
  side : Small (costAt a) (fun i => (a i).p.b)
  k : Small (costAt a) (fun i => (a i).p.k)
  j : Small (costAt a) (fun i => (a i).p.j)
  n : Small (costAt a) (fun i => (a i).p.n)
  s : Small (costAt a) s
  v : Small (costAt a) v
  u : Small (costAt a) (fun i => SimplexSize.u (a i).p.k)
  h : Small (costAt a) (fun i => SimplexSize.h (a i).p.k)
  S : Small (costAt a) (fun i => SimplexSize.S 64 (a i).p.k)
  J : Small (costAt a) (fun i => SimplexSize.J (a i).p.k)
  cardI : Small (costAt a) (fun i => card (a i).I)
  cardA : Small (costAt a) (fun i => card (a i).A)
  cardD : Small (costAt a) (fun i => card (a i).D)
  cardP : Small (costAt a) (fun i => card (a i).p.P)
  cardF : Small (costAt a) (fun i => card (a i).p.F)
  cardX : Small (costAt a) (fun i => card (a i).p.W.X)
  options : Small (fun j : Σ i, (a i).p.W.X => costAt a j.1)
    (fun j => card ((a j.1).p.W.OptionAt j.2))
  length : Small (costAt a) (fun i => (a i).hs.length)
  precision : Small (fun j : Σ i, Fin (a i).hs.length => costAt a j.1)
    (fun j => (a j.1).hs.get j.2)
  overhead : Small (costAt a) (fun i => Tower.overhead (a i).hs)
  work : Small (costAt a) (fun i => (a i).work)
  modulus : Small (costAt a) (fun i => (a i).p.modulus)
  rep : Small (fun j : Σ i, (a i).K => costAt a j.1)
    (fun j => ((a j.1).rep j.2).length)

theorem sizes : Sizes a := by
  let B := costAt a
  have side := Size.small_side (fun i => (a i).p.b)
  have u' : Small B (fun i => u (a i).p.k) := side.mono fun i => (a i).p.axes_bound
  have pk : Small B (fun i => 2^(a i).p.k) := u'.mono fun i => dyadic_square _
  have k' : Small B (fun i => (a i).p.k) := pk.mono fun _ => Nat.lt_two_pow_self.le
  have dep : Small B (fun i => depth (a i).p.k) := (Small.const B 6).mul k'
  have n' : Small B (fun i => (a i).p.n) :=
    ((Small.const B 9).mul (side.pow 4)).mono fun i => (a i).p.padded_bound
  have f : Small B (fun i => card (a i).p.F) := n'.mono fun i => (a i).p.tag_bound
  have aux := (Small.const B 36).mul (side.pow 6)
  have ov : Small B (fun i => Tower.overhead (a i).hs) :=
    ((Small.base B).pow 2).mono fun i => (a i).stack_bound
  have m : Small B (fun i => (a i).p.modulus) := by
    have t := (Small.const B 2).mul (Size.small_cubic fun i => (a i).p.b)
    exact ((Small.const B 1).add (t.mul ((side.pow 6).add (.const _ 1)))).mono
      (fun i => OffsetModuli.modulus_bound (a i).p.axes_bound ⟨_,Nat.lt_succ_of_le (a i).p.small⟩)
  refine {
    side := side
    k := k'
    j := (side.pow 6).mono fun i => (a i).p.small
    n := n'
    s := dep.mono fun i => (a i).height
    v := u'.mono fun i => (a i).v_bound
    u := u'
    h := (u'.add (.const B 1)).mono fun i => Nat.succ_le_succ (Nat.div_le_self ..)
    S := (side.pow 3).mono fun i => (Nat.le_add_right _ _).trans (Size.shell_bound (a i).p.ready)
    J := pk.mono fun i => Nat.div_le_self ..
    cardI := n'.mono fun i => (a i).original_bound
    cardA := aux.mono fun i => (a i).auxiliary (a i).wa
    cardD := aux.mono fun i => (a i).auxiliary (a i).wd
    cardP := (f.mul (pk.pow 64)).mono fun i => ?_
    cardF := f
    cardX := (side.pow 4).mono fun i => (a i).p.sites
    options := (Small.base _).mono fun j => ((a j.1).p.options _).trans (Size.base_le _)
    length := (dep.add (.const B 2)).mono fun i => (Nat.le_add_right _ _).trans_eq (a i).hlen
    precision := ((side.pow 16).reindex Sigma.fst).mono fun j => (a j.1).hmax _ (List.get_mem ..)
    overhead := ov
    work := (Small.base _).mono fun i => (a i).affordable.trans (Size.query_le _)
    modulus := m
    rep := ((ov.mul (m.add (.const B 1))).reindex Sigma.fst).mono
      fun j => (a j.1).p.code_size _ j.2
  }
  rw [← pow_mul,Nat.mul_comm _ 64]
  exact (a i).p.sched.pack

end Job
end
end Sudoku.Frontier.Offset.Runner
