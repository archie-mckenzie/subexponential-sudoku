import Sudoku.Offset.SimplexCallWing

/-! The two auxiliary row-to-column bijections may be chosen independently
in rank order. The matrix entries, reordering signs, support, and inductive
invariants below all use the very same supplied bijections. -/
namespace Sudoku.Frontier.SimplexCall
open Finset Matrix SimplexBlockSplit SimplexColorPair
open scoped Classical
noncomputable section

variable {W : Pool} {K I A B D : Type} [CommRing K] [Fintype A]

def wingWith (c : I → Bool) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (e : p.Match) (b : Bool) (a : Pick W) :=
  p.branch (SimplexBorderPair.extend (M a) (U a) V l) c e b

theorem wingWith_original (c : I → Bool) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (e : p.Match) (b : Bool) (a : Pick W) (i j : Fiber c b) :
    wingWith c M U V l p e b a (.inl i) (.inl j) = M a (.inl i.val) (.inl j.val) :=
  SimplexBorderPair.branch_original (M a) (U a) V l c p e b i j

theorem wingWith_reads (site : I → W.X) (c : W.X → Bool)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (e : p.Match) (b : Bool)
    (rm : Reads site M) (ru : Reads site U) :
    Reads (site ∘ Subtype.val) (wingWith (c ∘ site) M U V l p e b) := by
  constructor
  · intro a a' i h
    have he : SimplexBorderPair.extend (M a) (U a) V l (.inl i.val) =
        SimplexBorderPair.extend (M a') (U a') V l (.inl i.val) :=
      SimplexBorderPair.extend_agree (M a) (U a) V l (M a') (U a') (.inl i.val)
        (rm.row a a' i.val h) (ru.row a a' i.val h)
    funext j
    cases j <;> simp only [wingWith, Pair.branch_ll, Pair.branch_lr, he]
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
    cases j <;> simp only [wingWith, Pair.branch_rl, Pair.branch_rr, he]

open private exchange paired from Sudoku.Offset.SimplexCallSplit

variable [Fintype I] [Fintype B] [Fintype D] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

omit [Fintype B] [DecidableEq B] [Fintype D] in
theorem wingWith_supports (s : Finset W.X) (site : I → W.X) (mem : ∀ i, site i ∈ s)
    (c : W.X → Bool) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : Pair (A ⊕ ↥l)) (e : p.Match) (b : Bool)
    (rm : Reads site M) (ru : Reads site U) :
    Supports (part s c b) (fun a => (wingWith (c ∘ site) M U V l p e b a).det) := by
  have hs : ∀ i : Fiber (c ∘ site) b, (site ∘ Subtype.val) i ∈ part s c b :=
    fun i => mem_filter.mpr ⟨mem i.val, i.property⟩
  intro a a' ha
  exact congrArg det ((wingWith_reads site c M U V l p e b rm ru).supports hs a a' ha)

/-- Each pair of direction subsets gives two independent color assignments
on the enlarged determinants. The original row colors remain synchronized. -/
theorem join_split_with (s : Finset W.X) (t : ∀ x, W.OptionAt x → K)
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
      ∑ l ∈ univ.filter (fun l : Finset D => (∑ d ∈ l, cost d) < H),
      ∑ p : Pair (A ⊕ ↥l),
      ∑ m ∈ univ.filter (fun m : Finset D => (∑ d ∈ m, cost d) < H),
      ∑ q : Pair (B ⊕ ↥m),
        sign K (c ∘ site) p.1.1 p.1.2 (e l p) * sign K (c ∘ site) q.1.1 q.1.2 (f m q) *
        join (part s c false) t (wingWith (c ∘ site) M U V l p (e l p) false) (wingWith (c ∘ site) N Y Z m q (f m q) false) *
        join (part s c true) t (wingWith (c ∘ site) M U V l p (e l p) true) (wingWith (c ∘ site) N Y Z m q (f m q) true) := by
  let d := univ.filter (fun l : Finset D => (∑ i ∈ l, cost i) < H)
  let lhs (a : Pick W) (l : Finset D) (p : Pair (A ⊕ ↥l)) :=
    sign K (c ∘ site) p.1.1 p.1.2 (e l p) *
      (wingWith (c ∘ site) M U V l p (e l p) false a).det * (wingWith (c ∘ site) M U V l p (e l p) true a).det
  let rhs (a : Pick W) (m : Finset D) (q : Pair (B ⊕ ↥m)) :=
    sign K (c ∘ site) q.1.1 q.1.2 (f m q) *
      (wingWith (c ∘ site) N Y Z m q (f m q) false a).det * (wingWith (c ∘ site) N Y Z m q (f m q) true a).det
  have first (a : Pick W) : (M a + U a * V).det = ∑ l ∈ d, ∑ p, lhs a l p :=
    SimplexBorderPair.eq_sum_with (M a) (U a) V ε H cost nil (divU a) (c ∘ site) (hm a) e
  have second (a : Pick W) : (N a + Y a * Z).det = ∑ m ∈ d, ∑ q, rhs a m q :=
    SimplexBorderPair.eq_sum_with (N a) (Y a) Z ε H cost nil (divY a) (c ∘ site) (hn a) f
  unfold join
  simp_rw [first, second]
  rw [exchange (live W s) d (weight s t) lhs rhs]
  refine sum_congr rfl fun l _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun m _ => sum_congr rfl fun q _ => ?_
  exact paired s c t
    (fun b a => (wingWith (c ∘ site) M U V l p (e l p) b a).det)
    (fun b a => (wingWith (c ∘ site) N Y Z m q (f m q) b a).det)
    (sign K (c ∘ site) p.1.1 p.1.2 (e l p)) (sign K (c ∘ site) q.1.1 q.1.2 (f m q))
    (fun b => wingWith_supports s site mem c M U V l p (e l p) b rm ru)
    (fun b => wingWith_supports s site mem c N Y Z m q (f m q) b rn ry)


end

noncomputable section
variable {W : Pool} {I K A D P F : Type} {u h S J R : ℕ} [CommRing K] [Fintype A]
  {r : Route W I P F (u+1) h S J} {d : Data K P F (u+1) h}
  {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K}

theorem Fits.wing_fits_with (hm : Fits r d R M) (i : Fin (u+1))
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : SimplexColorPair.Pair (A ⊕ ↥l)) (e : p.Match) (b : Bool)
    (ru : Reads r.site U) :
    Fits (r.cut i b) (d.drop i) R
      (wingWith (r.shade i ∘ r.site) (localM r d R i M) U V l p e b) := by
  refine ⟨wingWith_reads r.site (r.shade i) _ U V l p e b (hm.localM_reads i) ru, ?_⟩
  intro a x y
  rw [wingWith_original]
  exact r.rest_same d R i b a x y

end
end Sudoku.Frontier.SimplexCall
