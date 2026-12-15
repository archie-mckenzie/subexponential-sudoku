import Sudoku.Offset.OffsetBorderGeneric
import Sudoku.Offset.OffsetBorderSplit
import Sudoku.Offset.SimplexCallExplicit

/-! Sum both ordered families of border witnesses before reading the
two children. The factors include opposite signs when the auxiliary
row and column permutations differ by a transposition. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexBlockSplit SimplexColorPair SimplexCall Finset
open scoped Classical
noncomputable section

variable {K I A B D P F : Type} {W : Pool}
  [Fintype I] [Fintype A] [Fintype B] [Fintype D] [Fintype P] [Fintype F]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [CommRing K] [DecidableEq F]

private theorem both_terms (d : D → ℕ) (H : ℕ)
    (f : ∀ l : Finset D, Pair (A ⊕ ↥l) → ∀ m : Finset D, Pair (B ⊕ ↥m) → K) :
    (∑ l ∈ univ.filter (fun l : Finset D => (∑ z ∈ l, d z) < H),
      ∑ p : Pair (A ⊕ ↥l),
      ∑ m ∈ univ.filter (fun m : Finset D => (∑ z ∈ m, d z) < H),
      ∑ q : Pair (B ⊕ ↥m), f l p m q) =
    ∑ a : Border.Term A d H, ∑ b : Border.Term B d H, f a.1.val a.2 b.1.val b.2 := by
  refine Eq.trans ?_ (Border.sum_term A d H
    (fun l p => ∑ b : Border.Term B d H, f l p b.1.val b.2)).symm
  exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => (Border.sum_term B d H (f l p)).symm

private theorem ordered (s : Finset W.X) (t : ∀ x, W.OptionAt x → K)
    (site : I → W.X) (mem : ∀ i, site i ∈ s) (c : W.X → Bool)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)
    (Y : Pick W → Matrix (I ⊕ B) D K) (Z : Matrix D (I ⊕ B) K)
    (ε : K) (H : ℕ) (cost : D → ℕ) (nil : ε ^ H = 0)
    (divU : ∀ a i d, ε ^ cost d ∣ U a i d) (divY : ∀ a i d, ε ^ cost d ∣ Y a i d)
    (rm : Reads site M) (ru : Reads site U) (rn : Reads site N) (ry : Reads site Y)
    (hm : ∀ a i j, c (site i) ≠ c (site j) → M a (.inl i) (.inl j) = 0)
    (hn : ∀ a i j, c (site i) ≠ c (site j) → N a (.inl i) (.inl j) = 0)
    (e : ∀ l : Finset D, ∀ p : Pair (A ⊕ ↥l), p.Match)
    (f : ∀ m : Finset D, ∀ q : Pair (B ⊕ ↥m), q.Match) :
    join s t (fun a => M a + U a * V) (fun a => N a + Y a * Z) =
      ∑ a : Border.Term A cost H, ∑ b : Border.Term B cost H,
        sign K (c ∘ site) a.2.1.1 a.2.1.2 (e a.1.val a.2) * sign K (c ∘ site) b.2.1.1 b.2.1.2 (f b.1.val b.2) *
        join (part s c false) t (wingWith (c ∘ site) M U V a.1.val a.2 (e a.1.val a.2) false) (wingWith (c ∘ site) N Y Z b.1.val b.2 (f b.1.val b.2) false) *
        join (part s c true) t (wingWith (c ∘ site) M U V a.1.val a.2 (e a.1.val a.2) true) (wingWith (c ∘ site) N Y Z b.1.val b.2 (f b.1.val b.2) true) := by
  refine (join_split_with s t site mem c M U V N Y Z ε H cost nil divU divY rm ru rn ry hm hn e f).trans ?_
  exact both_terms (A := A) (B := B) (K := K) cost H (fun l p m q =>
        sign K (c ∘ site) p.1.1 p.1.2 (e l p) * sign K (c ∘ site) q.1.1 q.1.2 (f m q) *
        join (part s c false) t (wingWith (c ∘ site) M U V l p (e l p) false) (wingWith (c ∘ site) N Y Z m q (f m q) false) *
        join (part s c true) t (wingWith (c ∘ site) M U V l p (e l p) true) (wingWith (c ∘ site) N Y Z m q (f m q) true))

variable {v h S J R H : ℕ}
  (r : Route W I P F (v+1) h S J) (d : Data K P F (v+1) h)
  (t : ∀ x, W.OptionAt x → K)
  (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
  (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)
  (hm : Fits r d R M) (hn : Fits r d R N)
  (i : Fin (v+1)) (ε : K) (nil : ε^H = 0)
  (f : Factors r d R i ε M) (g : Factors r d R i ε N)
local notation "E" => Directions P F (v+1) h S J

set_option maxHeartbeats 450000

private theorem same_univ {X : Type} {p q : Fintype X} : @univ X p = @univ X q := by
  rw [Subsingleton.elim p q]

include hm hn nil in
theorem joined
    (e : ∀ l : Finset E, ∀ p : Pair (A ⊕ ↥l), p.Match)
    (y : ∀ m : Finset E, ∀ q : Pair (B ⊕ ↥m), q.Match) :
    join r.active t M N =
    ∑ l : Border.Term A (cost R : E → ℕ) H, ∑ q : Border.Term B (cost R : E → ℕ) H,
      sign K (r.shade i ∘ r.site) l.2.1.1 l.2.1.2 (e l.1.val l.2) *
      sign K (r.shade i ∘ r.site) q.2.1.1 q.2.1.2 (y q.1.val q.2) *
      join (part r.active (r.shade i) false) t
        (wingWith (r.shade i ∘ r.site) (localM r d R i M) f.U f.V l.1.val l.2 (e l.1.val l.2) false)
        (wingWith (r.shade i ∘ r.site) (localM r d R i N) g.U g.V q.1.val q.2 (y q.1.val q.2) false) *
      join (part r.active (r.shade i) true) t
        (wingWith (r.shade i ∘ r.site) (localM r d R i M) f.U f.V l.1.val l.2 (e l.1.val l.2) true)
        (wingWith (r.shade i ∘ r.site) (localM r d R i N) g.U g.V q.1.val q.2 (y q.1.val q.2) true) := by
  have main := ordered r.active t r.site r.mem (r.shade i)
    (localM r d R i M) f.U f.V (localM r d R i N) g.U g.V
    ε H (cost R) nil f.dvd g.dvd (hm.localM_reads i) f.read (hn.localM_reads i) g.read
    (r.localM_cross d R i M) (r.localM_cross d R i N) e y
  refine (congrArg₂ (join r.active t) (funext f.eq) (funext g.eq)).trans (main.trans ?_)
  refine sum_congr same_univ fun l _ => sum_congr same_univ fun q _ => ?_
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  all_goals with_reducible congr 1

end
end Sudoku.Frontier.Offset.Runner
