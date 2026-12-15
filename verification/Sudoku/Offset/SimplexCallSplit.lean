import Sudoku.Offset.SimplexCallLive
import Sudoku.Offset.SimplexBorderPair

/-! One exact contraction step for two bordered determinants sharing site
choices. Both determinants must use the same partition of original rows.
The two selections of directions and auxiliary assignments can be different. -/
namespace Sudoku.Frontier.SimplexCall
open Finset Matrix SimplexBlockSplit SimplexColorPair
open scoped Classical
noncomputable section

variable {W : Pool} {K I A B D : Type} [CommRing K] [Fintype A]

def wing (c : I → Bool) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (b : Bool) (a : Pick W) :=
  p.side (SimplexBorderPair.extend (M a) (U a) V l) c b

theorem wing_original (c : I → Bool) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (b : Bool) (a : Pick W) (i j : Fiber c b) :
    wing c M U V l p b a (.inl i) (.inl j) = M a (.inl i.val) (.inl j.val) :=
  SimplexBorderPair.branch_original (M a) (U a) V l c p p.e b i j

theorem wing_reads (site : I → W.X) (c : W.X → Bool)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (b : Bool)
    (rm : Reads site M) (ru : Reads site U) :
    Reads (site ∘ Subtype.val) (wing (c ∘ site) M U V l p b) := by
  constructor
  · intro a a' i h
    have he : SimplexBorderPair.extend (M a) (U a) V l (.inl i.val) =
        SimplexBorderPair.extend (M a') (U a') V l (.inl i.val) :=
      SimplexBorderPair.extend_agree (M a) (U a) V l (M a') (U a') (.inl i.val)
        (rm.row a a' i.val h) (ru.row a a' i.val h)
    funext j
    cases j <;> simp only [wing, Pair.side_ll, Pair.side_lr, he]
  · intro a a' i
    have he : SimplexBorderPair.extend (M a) (U a) V l (.inr i.val) =
        SimplexBorderPair.extend (M a') (U a') V l (.inr i.val) := by
      cases i.val with
      | inl z =>
        exact SimplexBorderPair.extend_agree (M a) (U a) V l (M a') (U a') (.inr z)
          (rm.extra a a' z) (ru.extra a a' z)
      | inr z =>
        funext j
        rcases j with j | (a|t) <;> rfl
    funext j
    cases j <;> simp only [wing, Pair.side_rl, Pair.side_rr, he]

private theorem exchange {X L : Type} {P Q : L → Type}
    [∀ l, Fintype (P l)] [∀ m, Fintype (Q m)]
    (x : Finset X) (d : Finset L) (w : X → K)
    (f : X → ∀ l, P l → K) (g : X → ∀ m, Q m → K) :
    (∑ a ∈ x, w a * (∑ l ∈ d, ∑ p, f a l p) * (∑ m ∈ d, ∑ q, g a m q)) =
      ∑ l ∈ d, ∑ p, ∑ m ∈ d, ∑ q, ∑ a ∈ x, w a * f a l p * g a m q := by
  have expand (a : X) :
      w a * (∑ l ∈ d, ∑ p, f a l p) * (∑ m ∈ d, ∑ q, g a m q) =
        ∑ l ∈ d, ∑ p, ∑ m ∈ d, ∑ q, w a * f a l p * g a m q := by
    rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [mul_sum, mul_assoc]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_comm

private theorem paired (s : Finset W.X) (c : W.X → Bool) (t : ∀ x, W.OptionAt x → K)
    (f g : Bool → Pick W → K) (i j : K)
    (hf : ∀ b, Supports (part s c b) (f b)) (hg : ∀ b, Supports (part s c b) (g b)) :
    (∑ a ∈ live W s, weight s t a * (i * f false a * f true a) * (j * g false a * g true a)) =
    i * j *
      (∑ a ∈ live W (part s c false), weight (part s c false) t a * f false a * g false a) *
      (∑ a ∈ live W (part s c true), weight (part s c true) t a * f true a * g true a) := by
  have h : ∀ b, Supports (part s c b) (fun a => f b a * g b a) := by
    intro b a a' ha
    exact congrArg₂ (· * ·) (hf b a a' ha) (hg b a a' ha)
  simp_rw [mul_assoc (weight (part s c _) t _)]
  rw [mul_assoc (i * j), ← split_live s c t _ h, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ac_rfl

variable [Fintype I] [Fintype B] [Fintype D] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

omit [Fintype B] [DecidableEq B] [Fintype D] in
theorem wing_supports (s : Finset W.X) (site : I → W.X) (mem : ∀ i, site i ∈ s)
    (c : W.X → Bool) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (b : Bool)
    (rm : Reads site M) (ru : Reads site U) :
    Supports (part s c b) (fun a => (wing (c ∘ site) M U V l p b a).det) := by
  have hs : ∀ i : Fiber (c ∘ site) b, (site ∘ Subtype.val) i ∈ part s c b :=
    fun i => mem_filter.mpr ⟨mem i.val, i.property⟩
  intro a a' ha
  exact congrArg det ((wing_reads site c M U V l p b rm ru).supports hs a a' ha)

/-- Each pair of direction subsets gives two independent color assignments
on the enlarged determinants. The original row colors remain synchronized. -/
theorem join_split (s : Finset W.X) (t : ∀ x, W.OptionAt x → K)
    (site : I → W.X) (mem : ∀ i, site i ∈ s) (c : W.X → Bool)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)
    (Y : Pick W → Matrix (I ⊕ B) D K) (Z : Matrix D (I ⊕ B) K)
    (ε : K) (H : ℕ) (cost : D → ℕ) (nil : ε ^ H = 0)
    (divU : ∀ a i d, ε ^ cost d ∣ U a i d) (divY : ∀ a i d, ε ^ cost d ∣ Y a i d)
    (rm : Reads site M) (ru : Reads site U) (rn : Reads site N) (ry : Reads site Y)
    (hm : ∀ a i j, c (site i) ≠ c (site j) → M a (.inl i) (.inl j) = 0)
    (hn : ∀ a i j, c (site i) ≠ c (site j) → N a (.inl i) (.inl j) = 0) :
    join s t (fun a => M a + U a * V) (fun a => N a + Y a * Z) =
      ∑ l ∈ univ.filter (fun l : Finset D => (∑ d ∈ l, cost d) < H),
      ∑ p : Pair (A ⊕ ↥l),
      ∑ m ∈ univ.filter (fun m : Finset D => (∑ d ∈ m, cost d) < H),
      ∑ q : Pair (B ⊕ ↥m),
        sign K (c ∘ site) p.1.1 p.1.2 p.e * sign K (c ∘ site) q.1.1 q.1.2 q.e *
        join (part s c false) t (wing (c ∘ site) M U V l p false) (wing (c ∘ site) N Y Z m q false) *
        join (part s c true) t (wing (c ∘ site) M U V l p true) (wing (c ∘ site) N Y Z m q true) := by
  let d := univ.filter (fun l : Finset D => (∑ i ∈ l, cost i) < H)
  let f (a : Pick W) (l : Finset D) (p : Pair (A ⊕ ↥l)) :=
    sign K (c ∘ site) p.1.1 p.1.2 p.e *
      (wing (c ∘ site) M U V l p false a).det * (wing (c ∘ site) M U V l p true a).det
  let g (a : Pick W) (m : Finset D) (q : Pair (B ⊕ ↥m)) :=
    sign K (c ∘ site) q.1.1 q.1.2 q.e *
      (wing (c ∘ site) N Y Z m q false a).det * (wing (c ∘ site) N Y Z m q true a).det
  have first (a : Pick W) : (M a + U a * V).det = ∑ l ∈ d, ∑ p, f a l p :=
    SimplexBorderPair.eq_sum (M a) (U a) V ε H cost nil (divU a) (c ∘ site) (hm a)
  have second (a : Pick W) : (N a + Y a * Z).det = ∑ m ∈ d, ∑ q, g a m q :=
    SimplexBorderPair.eq_sum (N a) (Y a) Z ε H cost nil (divY a) (c ∘ site) (hn a)
  unfold join
  simp_rw [first, second]
  rw [exchange (live W s) d (weight s t) f g]
  refine sum_congr rfl fun l _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun m _ => sum_congr rfl fun q _ => ?_
  exact paired s c t
    (fun b a => (wing (c ∘ site) M U V l p b a).det)
    (fun b a => (wing (c ∘ site) N Y Z m q b a).det)
    (sign K (c ∘ site) p.1.1 p.1.2 p.e) (sign K (c ∘ site) q.1.1 q.1.2 q.e)
    (fun b => wing_supports s site mem c M U V l p b rm ru)
    (fun b => wing_supports s site mem c N Y Z m q b rn ry)

end
end Sudoku.Frontier.SimplexCall
