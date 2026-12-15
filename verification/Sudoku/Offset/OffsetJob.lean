import Sudoku.Offset.OffsetModuli
import Sudoku.Offset.SimplexSearch
import Sudoku.Offset.SimplexModArrays
import Sudoku.Offset.OffsetNat

/-! Typed states of the determinant traversal. A program does not receive
the correctness fields, type descriptors, or a value of the join. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall SimplexRate SimplexSize
noncomputable section

abbrev Enum (X : Type) [Fintype X] := Fin (Fintype.card X) ≃ X

structure Plan where
  b : ℕ
  ready : SimplexSearch.ready b
  j : ℕ
  small : j ≤ b^6
  W : Pool
  P : Type
  F : Type
  [fp : Fintype P]
  [ff : Fintype F]
  [dp : DecidableEq P]
  [df : DecidableEq F]
  ep : Enum P
  ef : Enum F
  ex : Enum W.X
  eo : ∀ a, Enum (W.OptionAt a)
  sched : Schedule W P F 64 (kOf b) (M 64 (kOf b) b) (baseBits (kOf b) b)
  sites : Fintype.card W.X ≤ b^4
  options : ∀ a, Fintype.card (W.OptionAt a) ≤ 2^(baseBits (kOf b) b)

attribute [instance] Plan.fp Plan.ff Plan.dp Plan.df
namespace Plan
variable (p : Plan)
abbrev k := kOf p.b
abbrev n := M 64 p.k p.b
abbrev bits := baseBits p.k p.b
abbrev modulus := OffsetModuli.modulus (u p.k) p.j
def base := SimplexModArrays.residues (m := p.modulus) (B := p.modulus)
  (by unfold modulus OffsetModuli.modulus; omega) Nat.lt_two_pow_self
abbrev tower (hs : List ℕ) := SimplexModArrays.tower p.base hs
abbrev coeff (hs : List ℕ) := (p.tower hs).scalar
instance ring (hs : List ℕ) : CommRing (p.coeff hs) := (p.tower hs).ring
def embed : (hs : List ℕ) → ZMod p.modulus →+* p.coeff hs
  | [] => RingHom.id _
  | h::hs => (algebraMap (p.coeff hs) (SimplexJets.Jet (p.coeff hs) h)).comp (embed hs)
def code : (hs : List ℕ) → p.coeff hs → Bits
  | [], z => unary (ZMod.val (n := p.modulus) z)
  | t :: hs, z => (List.finRange t).flatMap fun i =>
      pair (code hs (SimplexJetArrays.pack (H:=t) (K:=p.coeff hs) z i)) []
end Plan

structure Job (s v : ℕ) where
  p : Plan
  hs : List ℕ
  hlen : hs.length + s = depth p.k + 2
  hpos : ∀ a ∈ hs, 0 < a
  hmax : ∀ a ∈ hs, a ≤ p.b^16
  height : s ≤ depth p.k
  axes : v = u p.k - depth p.k + s
  I : Type
  A : Type
  D : Type
  [fi : Fintype I]
  [fa : Fintype A]
  [fd : Fintype D]
  [di : DecidableEq I]
  [da : DecidableEq A]
  [dd : DecidableEq D]
  ei : Enum I
  ea : Enum A
  ed : Enum D
  route : Route p.W I p.P p.F v (h p.k) (S 64 p.k) (J p.k)
  d : Data (p.coeff hs) p.P p.F v (h p.k)
  group : ∀ j, Fintype.card {i // d.g i = j} ≤ r p.k
  t : ∀ x, p.W.OptionAt x → p.coeff hs
  L : Pick p.W → Matrix (I ⊕ A) (I ⊕ A) (p.coeff hs)
  R : Pick p.W → Matrix (I ⊕ D) (I ⊕ D) (p.coeff hs)
  wa : room 64 p.k p.n s A
  wd : room 64 p.k p.n s D
  fl : Fits route d p.k L
  fr : Fits route d p.k R
  affordable : charge 64 p.k p.n p.bits s A D ≤ 2^SimplexSearch.queryBits p.b

attribute [instance] Job.fi Job.fa Job.fd Job.di Job.da Job.dd
namespace Job
variable {s v : ℕ} (a : Job s v)
abbrev K := a.p.coeff a.hs
abbrev rep := a.p.code a.hs
abbrev work := charge 64 a.p.k a.p.n a.p.bits s a.A a.D
def value := join a.route.active a.t a.L a.R
def out : Bits := a.rep a.value
end Job
end
end Sudoku.Frontier.Offset.Runner
