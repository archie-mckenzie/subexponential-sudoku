import Sudoku.Offset.SimplexResidueDrive
import Sudoku.Offset.SimplexCallExplicit
import Sudoku.Offset.SimplexSizeWidth
import Sudoku.Offset.SimplexBorderVisit

/-! At one interpolation node we generate the two subsets of directions,
choose balanced row and column colors independently for each border,
and recurse twice per surviving term. -/
namespace Sudoku.Frontier.SimplexCall
open Finset SimplexTaperPacket SimplexSize SimplexRate SimplexColorPair
open SimplexBlockSplit (sign)
open scoped Classical
noncomputable section
variable {W : Pool} {I A B K P F : Type} {c k n b₀ s v : ℕ}
    [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
    [CommRing K] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev stageDirs (P F : Type) (c k v : ℕ) := Directions P F v (h k) (S c k) (J k)
abbrev nodeWork (A B P F : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] (c k n b₀ s v : ℕ) :=
  SimplexBorderRun.work A B c k n b₀ (early c k n) (late k n) s
    (cost k : stageDirs P F c k v → ℕ)

/-- Saturated prefixes are pruned before enumeration. No duplicate removal
or scan of the full powerset enters the algorithm. -/
def generate {D : Type} [Fintype D] [DecidableEq D] (cost : D → ℕ) (H : ℕ) :
    Finset (Finset D) :=
  ⟨(SimplexRateEnum.run cost univ.toList H).1, SimplexRateEnum.nodup cost (nodup_toList _) _⟩

theorem generate_eq {D : Type} [Fintype D] [DecidableEq D] (cost : D → ℕ) (H : ℕ) :
    generate cost H = univ.filter (fun l : Finset D => (∑ j ∈ l, cost j) < H) := by
  rw [← SimplexRateEnum.complete]
  ext l
  rw [List.mem_toFinset]
  rfl

private def combine {D : Type} [Fintype D] [DecidableEq D]
    (a : Finset W.X) (t : ∀ x, W.OptionAt x → K)
    (site : I → W.X) (mem : ∀ i, site i ∈ a) (col : W.X → Bool)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)
    (Y : Pick W → Matrix (I ⊕ B) D K) (Z : Matrix D (I ⊕ B) K)
    (ε : K) (c k n b₀ s : ℕ) (cost : D → ℕ) (nil : ε ^ order c k n s = 0)
    (divU : ∀ a i d, ε ^ cost d ∣ U a i d) (divY : ∀ a i d, ε ^ cost d ∣ Y a i d)
    (rm : Reads site M) (ru : Reads site U) (rn : Reads site N) (ry : Reads site Y)
    (hm : ∀ a i j, col (site i) ≠ col (site j) → M a (.inl i) (.inl j) = 0)
    (hn : ∀ a i j, col (site i) ≠ col (site j) → N a (.inl i) (.inl j) = 0)
    (children : ∀ (l : Finset D) (p : Pair (A ⊕ ↥l))
      (m : Finset D) (q : Pair (B ⊕ ↥m)) (b : Bool),
      Paid (join (part a col b) t (wing (col ∘ site) M U V l p b) (wing (col ∘ site) N Y Z m q b))
        (SimplexBorderRun.child c k n b₀ (early c k n) (late k n) s p q b)) :
    Paid (join a t (fun j => M j + U j * V) (fun j => N j + Y j * Z))
      (SimplexBorderRun.work A B c k n b₀ (early c k n) (late k n) s cost) := by
  let terms := generate cost (order c k n s)
  let piece (l : Finset D) (p : Pair (A ⊕ ↥l)) (m : Finset D) (q : Pair (B ⊕ ↥m)) :=
    Paid.pair b₀ (sign K (col ∘ site) p.1.1 p.1.2 p.e * sign K (col ∘ site) q.1.1 q.1.2 q.e)
      (children l p m q false) (children l p m q true)
  refine ⟨∑ l ∈ terms, ∑ p, ∑ m ∈ terms, ∑ q, (piece l p m q).value,
    ∑ l ∈ terms, ∑ p, ∑ m ∈ terms, ∑ q, (piece l p m q).work, ?_, ?_⟩
  · unfold terms
    rw [generate_eq, join_split a t site mem col M U V N Y Z ε (order c k n s)
      cost nil divU divY rm ru rn ry hm hn]
    exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => sum_congr rfl fun m _ =>
      sum_congr rfl fun q _ => (piece l p m q).exact_value
  · unfold SimplexBorderRun.work terms
    rw [generate_eq]
    exact sum_le_sum fun l _ => sum_le_sum fun p _ => sum_le_sum fun m _ =>
      sum_le_sum fun q _ => (piece l p m q).bounded

omit [DecidableEq P] [DecidableEq F] [DecidableEq A] in
private theorem reduced {D : Type} [Fintype D] (lev : Level c k n s (v+1) P F)
    (w : Fintype.card D ≤ width k c n) (ha : room c k n (s+1) A)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (b : Bool) :
    room c k n s (SimplexBlockSplit.Fiber p.1.1 b) := by
  unfold room
  refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
  rw [Fintype.card_sum,Fintype.card_coe,show depth k-s = depth k-(s+1)+1 by
    have := lev.level; omega,add_mul,one_mul]
  exact Nat.add_le_add ha ((card_le_univ l).trans w)

set_option maxHeartbeats 550000 in
private def descend {D : Type} [Fintype D] [DecidableEq D] (lev : Level c k n s (v+1) P F) (down : SimplexResidue.At K W P F c k n b₀ s)
    (r₀ : Route W I P F (v+1) (h k) (S c k) (J k))
    (d : Data K P F (v+1) (h k))
    (hg : ∀ j, Fintype.card {i // d.g i = j} ≤ r k)
    (t : ∀ x, W.OptionAt x → K)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)
    (wa : room c k n (s+1) A) (wb : room c k n (s+1) B)
    (hm : Fits r₀ d k M) (hn : Fits r₀ d k N)
    (i : Fin (v+1)) (ε : K) (nil : ε^order c k n s = 0)
    (w : Fintype.card D ≤ width k c n) (weight : D → ℕ)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (Y : Pick W → Matrix (I ⊕ B) D K) (Z : Matrix D (I ⊕ B) K)
    (divU : ∀ a x j, ε ^ weight j ∣ U a x j) (divY : ∀ a x j, ε ^ weight j ∣ Y a x j)
    (ru : Reads r₀.site U) (ry : Reads r₀.site Y)
    (eqM : ∀ a, M a = localM r₀ d k i M a + U a * V)
    (eqN : ∀ a, N a = localM r₀ d k i N a + Y a * Z) :
    Paid (join r₀.active t M N)
      (SimplexBorderRun.work A B c k n b₀ (early c k n) (late k n) s weight) := by
  let col := r₀.shade i ∘ r₀.site
  have hv : v = u k - depth k + s := by have := lev.axes_eq; omega
  have hg' : ∀ j, Fintype.card {x // (d.drop i).g x = j} ≤ r k := group_short d.g hg i
  let children (l : Finset D) (p : Pair (A ⊕ ↥l))
      (m : Finset D) (q : Pair (B ⊕ ↥m)) (b : Bool) :=
    down hv (r₀.cut i b) (d.drop i) hg' t
      (wing col (localM r₀ d k i M) U V l p b)
      (wing col (localM r₀ d k i N) Y Z m q b)
      (reduced lev w wa l p b) (reduced lev w wb m q b)
      (hm.wing_fits i U V l p b ru) (hn.wing_fits i Y Z m q b ry)
  let ans := combine r₀.active t r₀.site r₀.mem (r₀.shade i)
    (localM r₀ d k i M) U V (localM r₀ d k i N) Y Z ε c k n b₀ s
    weight nil divU divY (hm.localM_reads i) ru (hn.localM_reads i) ry
    (r₀.localM_cross d k i M) (r₀.localM_cross d k i N) children
  exact ans.cast (congrArg₂ (join r₀.active t) (funext eqM).symm (funext eqN).symm) le_rfl


set_option maxHeartbeats 500000 in
def node (lev : Level c k n s (v+1) P F) (down : SimplexResidue.At K W P F c k n b₀ s)
    (r₀ : Route W I P F (v+1) (h k) (S c k) (J k))
    (d : Data K P F (v+1) (h k))
    (hg : ∀ j, Fintype.card {i // d.g i = j} ≤ r k)
    (t : ∀ x, W.OptionAt x → K)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)
    (wa : room c k n (s+1) A) (wb : room c k n (s+1) B)
    (hm : Fits r₀ d k M) (hn : Fits r₀ d k N)
    (i : Fin (v+1)) (ε : K) (nil : ε^order c k n s = 0)
    (ha : ε ∣ d.a i) (hw : ∀ z, ε^k ∣ d.v z i - d.w z (d.g i)) :
    Paid (join r₀.active t M N) (nodeWork A B P F c k n b₀ s (v+1)) := by
  let f := hm.factors lev.toLarge.kpos i ε ha hw
  let g := hn.factors lev.toLarge.kpos i ε ha hw
  exact descend lev down r₀ d hg t M N wa wb hm hn i ε nil lev.dir_le (cost k)
    f.U f.V g.U g.V f.dvd g.dvd f.read g.read f.eq g.eq

end
end Sudoku.Frontier.SimplexCall
