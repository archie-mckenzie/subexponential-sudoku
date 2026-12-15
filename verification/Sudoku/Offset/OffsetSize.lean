import Sudoku.Offset.OffsetSizeChoose
import Sudoku.Offset.SimplexSmall
import Sudoku.Offset.SimplexRateRouting

/-! Arithmetic behind the offset solver, including the exact number of
monomials in the shell. The side is read in unary. The only size promise
beyond the side threshold is room for a unary number of size 2^(b^3). -/
namespace Sudoku.Frontier.Offset.Size
open SimplexSearch

variable {ι : Type} {T b : ι → ℕ} {x : ι → Bits}
variable (hb : Fast T x (fun i => unary (b i))) (good : ∀ i, ready (b i))
  (ht : Small T (fun i => 2^((b i)^3)))

private theorem bounds {n : ℕ} (ok : ready n) :
    let k := SimplexSize.kOf n
    let u := SimplexSize.u k
    2 ≤ n ∧ 2^k ≤ u ∧ 2^u ≤ n ∧ u+1 ≤ n := by
  intro k u
  have lo := (SimplexSize.log_bounds ok.1).1
  have e : 2^u ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show u ≤ 16*u by omega)).trans (SimplexSize.side_lower lo)
  exact ⟨by have := Nat.log2_le_self n; have := ok.1; omega, SimplexSize.dyadic_square k,
    e, Nat.lt_two_pow_self.trans_le e⟩

theorem shell_bound {n : ℕ} (ok : ready n) :
    let k := SimplexSize.kOf n
    SimplexSize.S 64 k + SimplexSize.h k ≤ n^3 := by
  intro k
  obtain ⟨hn,ht,_,hu⟩ := bounds ok
  have hh : SimplexSize.h k ≤ n := Nat.succ_le_succ (Nat.div_le_self _ _) |>.trans hu
  have hj : SimplexSize.J k / SimplexSize.q 64 k ≤ n :=
    (Nat.div_le_self _ _).trans <| (Nat.div_le_self _ _).trans <|
      ht.trans <| (Nat.le_succ _).trans hu
  calc
    _ = SimplexSize.h k * (SimplexSize.J k / SimplexSize.q 64 k + 1) :=
      (Nat.mul_succ _ _).symm
    _ ≤ n * n^2 := Nat.mul_le_mul hh (by nlinarith)
    _ = n^3 := (pow_succ' _ _).symm

theorem factorial_bound {n : ℕ} (ok : ready n) :
    (SimplexSize.u (SimplexSize.kOf n)).factorial ≤ 2^(n^3) := by
  let v := SimplexSize.u (SimplexSize.kOf n)
  have h : v ≤ n := (Nat.le_succ _).trans (bounds ok).2.2.2
  have p := (bounds ok).1
  calc
    v.factorial ≤ v^v := Nat.factorial_le_pow _
    _ ≤ (2^v)^v := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(v^2) := by rw [← pow_mul,sq]
    _ ≤ 2^(n^3) := Nat.pow_le_pow_right (by decide)
      ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) (by decide)))

local notation "κ" => (fun i => SimplexSize.kOf (b i))

include hb

theorem kOf : Fast T x (fun i => unary (κ i)) :=
  (hb.log2.div (Fast.const hb.1 (unary 16))).log2.div (Fast.const hb.1 (unary 2))

theorem depth : Fast T x (fun i => unary (SimplexSize.depth (κ i))) :=
  (Fast.const hb.1 (unary 6)).mul (kOf hb)

theorem q : Fast T x (fun i => unary (SimplexSize.q 64 (κ i))) :=
  (Fast.const hb.1 (unary 67)).mul (kOf hb)

theorem r : Fast T x (fun i => unary (SimplexSize.r (κ i))) :=
  (Fast.const hb.1 (unary 4)).mul (kOf hb)

theorem cap : Fast T x (fun i => unary (SimplexRateRoot.cap (b i))) := by
  have z := ((((Fast.const hb.1 (unary 4)).mul (hb.pow 4)).add (Fast.const hb.1 (unary 16))).log2.add (Fast.const hb.1 (unary 1))).pow 8
  exact z.congr (fun i => by simp only [SimplexRateRoot.cap,Nat.log2_eq_log_two])

include good

theorem u : Fast T x (fun i => unary (SimplexSize.u (κ i))) :=
  (Fast.const hb.1 (unary 2)).powVar ((Fast.const hb.1 (unary 2)).mul (kOf hb))
    (hb.small.mono fun i => (Nat.le_succ _).trans (bounds (good i)).2.2.2)

theorem powK : Fast T x (fun i => unary (2^(κ i))) :=
  (Fast.const hb.1 (unary 2)).powVar (kOf hb) ((u hb good).small.mono fun i => (bounds (good i)).2.1)

theorem words : Fast T x (fun i => unary (2^(SimplexSize.u (κ i)))) :=
  (Fast.const hb.1 (unary 2)).powVar (u hb good) (hb.small.mono fun i => (bounds (good i)).2.2.1)

theorem h : Fast T x (fun i => unary (SimplexSize.h (κ i))) :=
  ((u hb good).div (r hb)).add (Fast.const hb.1 (unary 1))

theorem J : Fast T x (fun i => unary (SimplexSize.J (κ i))) :=
  (powK hb good).div ((r hb).mul (kOf hb))

theorem S : Fast T x (fun i => unary (SimplexSize.S 64 (κ i))) :=
  (h hb good).mul ((J hb good).div (q hb))

theorem H {m : ι → ℕ} (hm : Fast T x (fun i => unary (m i))) :
    Fast T x (fun i => unary (SimplexSize.H 64 (κ i) (m i))) :=
  ((Fast.const hb.1 (unary 64)).mul ((kOf hb).sqrt.add (Fast.const hb.1 (unary 1)))).mul (hm.div (powK hb good))

include ht

theorem factorial : Fast T x (fun i => unary (SimplexSize.u (κ i)).factorial) :=
  (u hb good).factorial (ht.mono fun i => factorial_bound (good i))

theorem V : Fast T x (fun i => unary (SimplexSize.V 64 (κ i))) :=
  (h hb good).shellCard (S hb good) (J hb good)
    (ht.mono fun i => Nat.pow_le_pow_right (by decide) (shell_bound (good i)))

theorem K : Fast T x (fun i => unary (SimplexSize.K 64 (κ i))) :=
  (words hb good).mul (V hb good ht)

theorem B : Fast T x (fun i => unary (SimplexSize.B 64 (κ i) (b i))) :=
  (((Fast.const hb.1 (unary 8)).mul (hb.pow 4)).div ((K hb good ht).pow 2)).add (Fast.const hb.1 (unary 1))

theorem M : Fast T x (fun i => unary (SimplexSize.M 64 (κ i) (b i))) :=
  ((K hb good ht).pow 2).mul (B hb good ht)

theorem pad : Fast T x (fun i => unary (SimplexSize.M 64 (κ i) (b i) - (b i)^4)) :=
  (M hb good ht).sub (hb.pow 4)

theorem load : Fast T x (fun i => unary (SimplexRateRoot.load 64 (κ i) (b i))) :=
  (((cap hb).pow 2).add (Fast.const hb.1 (unary 2))).mul (((B hb good ht).div (words hb good)).add (Fast.const hb.1 (unary 1)))

end Sudoku.Frontier.Offset.Size
