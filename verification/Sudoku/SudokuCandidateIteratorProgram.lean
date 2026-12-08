import OAI.Algorithms.SubexponentialSAT.UnaryForPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
Fixed native coordinate loops for the Sudoku input frontend. The unary width
word is runtime data. Each coordinate loop copies that word, calls its fixed
body once per coordinate, advances its actual unary coordinate stack, and
physically clears the coordinate and countdown workspace on return.
-/

namespace Sudoku.SudokuCandidateIteratorProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open CounterForPrograms (budgetSum)

abbrev Data := State 8 40
abbrev Code := Cmd 8 40
abbrev unary (n : ℕ) : List Bool := List.replicate n true

def coordinate (i : Fin 6) : Fin 40 := ⟨3 + i.val, by omega⟩
def remaining (i : Fin 6) : Fin 40 := ⟨9 + i.val, by omega⟩

theorem coordinate_ne_remaining (i j : Fin 6) : coordinate i ≠ remaining j := by
  intro h
  have := congrArg (fun j : Fin 40 => j.val) h
  simp only [coordinate, remaining] at this
  omega

theorem coordinate_injective : Function.Injective coordinate := by
  intro i j h
  apply Fin.ext
  have := congrArg (fun j : Fin 40 => j.val) h
  simpa [coordinate] using this

theorem remaining_injective : Function.Injective remaining := by
  intro i j h
  apply Fin.ext
  have := congrArg (fun j : Fin 40 => j.val) h
  simpa [remaining] using this

@[simp] theorem coordinate_ne_zero (i : Fin 6) : coordinate i ≠ 0 := by
  intro h; have := congrArg (fun j : Fin 40 => j.val) h; simp [coordinate] at this
@[simp] theorem coordinate_ne_one (i : Fin 6) : coordinate i ≠ 1 := by
  intro h; have := congrArg (fun j : Fin 40 => j.val) h; simp [coordinate] at this; omega
@[simp] theorem coordinate_ne_two (i : Fin 6) : coordinate i ≠ 2 := by
  intro h; have := congrArg (fun j : Fin 40 => j.val) h; simp [coordinate] at this; omega
@[simp] theorem remaining_ne_zero (i : Fin 6) : remaining i ≠ 0 := by
  intro h; have := congrArg (fun j : Fin 40 => j.val) h; simp [remaining] at this
@[simp] theorem remaining_ne_one (i : Fin 6) : remaining i ≠ 1 := by
  intro h; have := congrArg (fun j : Fin 40 => j.val) h; simp [remaining] at this; omega
@[simp] theorem remaining_ne_two (i : Fin 6) : remaining i ≠ 2 := by
  intro h; have := congrArg (fun j : Fin 40 => j.val) h; simp [remaining] at this; omega

abbrev atom (a : StructuredProgram.Atom 8 40) : Code := .base (.atom a)

def push (target : Fin 40) (bit : Bool) : Code :=
  .seq (atom (.set 0 bit)) (atom (.push target 0))

def pushed (target : Fin 40) (bit : Bool) (d : Data) : Data :=
  ⟨Function.update d.regs 0 bit, Function.update d.stacks target (bit :: d.stacks target)⟩

theorem push_eval (target : Fin 40) (bit : Bool) (d : Data) :
    Eval (push target bit) 2 d (pushed target bit d) := by
  exact (Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 8) bit) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (.push target 0) _))

def copyWidth (i : Fin 6) : Code :=
  .call (StackRoutines.copyProgram 0 (remaining i) 2 0 1)

def copiedWidth (i : Fin 6) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 0 (remaining i) d.stacks⟩

theorem copyWidth_eval (i : Fin 6) (d : Data) (htmp : d.stacks 2 = []) :
    Eval (copyWidth i) (7 * (d.stacks 0).length + 5) d (copiedWidth i d) := by
  apply Eval.call
  exact ListRegisterProgram.copy_run 0 (remaining i) 2 0 1
    (remaining_ne_zero i).symm (by decide) (remaining_ne_two i).symm (by decide)
    d.regs d.stacks htmp

def clearCoordinate (i : Fin 6) : Code :=
  .call (StackRoutines.clearProgram (coordinate i) 0 1)

def clearedCoordinate (i : Fin 6) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks (coordinate i) []⟩

theorem clearCoordinate_eval (i : Fin 6) (d : Data) :
    Eval (clearCoordinate i) (2 * (d.stacks (coordinate i)).length + 3)
      d (clearedCoordinate i d) :=
  .call _ (ListRegisterProgram.clear_run (coordinate i) 0 1 d.regs d.stacks)

def ports (i : Fin 6) : UnaryForPrograms.Ports 8 40 := ⟨remaining i, 0, 1⟩

def Frame (i : Fin 6) (base d : Data) : Prop :=
  ∀ j, j ≠ coordinate i → j ≠ remaining i → j ≠ 1 → d.stacks j = base.stacks j

theorem frame_refl (i : Fin 6) (d : Data) : Frame i d d := fun _ _ _ _ => rfl

theorem frame_update {i : Fin 6} {base a b : Data} (h : Frame i base a)
    (target : Fin 40) (word : List Bool)
    (ht : target = coordinate i ∨ target = remaining i ∨ target = 1)
    (he : b.stacks = Function.update a.stacks target word) : Frame i base b := by
  intro j hc hr ho
  have hj : j ≠ target := by rcases ht with rfl | rfl | rfl <;> assumption
  rw [he, Function.update_of_ne hj]
  exact h j hc hr ho

abbrev OutputStep := ℕ → List Bool → List Bool

def CallbackSpec (i : Fin 6) (body : Code) (step : OutputStep)
    (cost : ℕ → ℕ) (base : Data) : Prop :=
  ∀ k d, k < (base.stacks 0).length → Frame i base d → d.stacks (coordinate i) = unary k →
    ∃ n e, n ≤ cost k ∧ Eval body n d e ∧
      e.stacks = Function.update d.stacks 1 (step k (d.stacks 1))

def foldOutput (step : OutputStep) : ℕ → List Bool → List Bool
  | 0, out => out
  | k + 1, out => step k (foldOutput step k out)

def bodyWithIncrement (i : Fin 6) (body : Code) : Code :=
  .seq body (push (coordinate i) true)

structure Invariant (i : Fin 6) (step : OutputStep) (base start : Data)
    (k : ℕ) (d : Data) : Prop where
  word : d.stacks (coordinate i) = unary k
  output : d.stacks 1 = foldOutput step k (start.stacks 1)
  frame : Frame i base d

theorem invariant_stable (i : Fin 6) (step : OutputStep) (base start : Data) :
    UnaryForPrograms.FrameStable (ports i) (Invariant i step base start) := by
  intro k a b hab hi
  refine ⟨(hab _ (coordinate_ne_remaining i i)).symm.trans hi.word,
    (hab 1 (remaining_ne_one i).symm).symm.trans hi.output, ?_⟩
  intro j hc hr ho
  exact (hab j hr).symm.trans (hi.frame j hc hr ho)

theorem loop_body_spec (i : Fin 6) (body : Code) (step : OutputStep) (cost : ℕ → ℕ)
    (base start : Data) (spec : CallbackSpec i body step cost base) :
    ∀ k, k < (base.stacks 0).length → ∀ d, Invariant i step base start k d →
      ∃ n e, n ≤ cost k + 2 ∧ Eval (bodyWithIncrement i body) n d e ∧
        e.stacks (remaining i) = d.stacks (remaining i) ∧
        Invariant i step base start (k + 1) e := by
  intro k hk d hi
  obtain ⟨n, e, hn, he, heq⟩ := spec k d hk hi.frame hi.word
  refine ⟨n + 2, pushed (coordinate i) true e, Nat.add_le_add_right hn 2,
    he.seq (push_eval _ _ _), ?_, ?_⟩
  · simp [ports, pushed, heq, (coordinate_ne_remaining i i).symm]
  · constructor
    · simp [pushed, heq, hi.word, List.replicate_succ]
    · simp [pushed, heq, hi.output, foldOutput, (coordinate_ne_one i).symm]
    · exact frame_update (frame_update hi.frame 1 _ (by simp) heq)
        (coordinate i) _ (by simp) rfl

/-- The bounded visit proof records exactly the real callbacks. In particular,
no callback contract is demanded at a coordinate outside the runtime range. -/
theorem visits_bounded (p : UnaryForPrograms.Ports 8 40) (body : Code)
    (I : ℕ → Data → Prop) (cost : ℕ → ℕ) (b : ℕ)
    (stable : UnaryForPrograms.FrameStable p I)
    (spec : ∀ k, k < b → ∀ d, I k d → ∃ n e,
      n ≤ cost k ∧ Eval body n d e ∧
        e.stacks p.counter = d.stacks p.counter ∧ I (k + 1) e)
    (word : List Bool) :
    ∀ k d, d.stacks p.counter = word → k + word.length = b → I k d →
      ∃ costs n e, UnaryForPrograms.Visits p body costs n d e ∧ I b e ∧
        costs.sum ≤ budgetSum cost k word.length := by
  induction word with
  | nil =>
    intro k d hw hkb hi
    have hp : I k (UnaryForPrograms.popped p d) := stable k d (UnaryForPrograms.popped p d)
      (fun j hj => (UnaryForPrograms.popped_other p d j hj).symm) hi
    have hk : k = b := by simpa using hkb
    exact ⟨[], 2, UnaryForPrograms.popped p d, .done d hw, hk ▸ hp, by simp [budgetSum]⟩
  | cons bit word ih =>
    intro k d hw hkb hi
    have hk : k < b := by simp only [List.length_cons] at hkb; omega
    have hp : I k (UnaryForPrograms.popped p d) := stable k d (UnaryForPrograms.popped p d)
      (fun j hj => (UnaryForPrograms.popped_other p d j hj).symm) hi
    obtain ⟨nb, e, hn, he, hc, hei⟩ := spec k hk (UnaryForPrograms.popped p d) hp
    have hew : e.stacks p.counter = word := by
      simp only [hc, UnaryForPrograms.popped_counter, hw, List.tail_cons]
    obtain ⟨costs, nt, f, ht, hfi, hcost⟩ := ih (k + 1) e hew
      (by simp only [List.length_cons] at hkb; omega) hei
    refine ⟨nb :: costs, nb + nt + 2, f,
      .step (by simp [hw]) he hc ht, hfi, ?_⟩
    simpa only [List.sum_cons, List.length_cons, budgetSum] using Nat.add_le_add hn hcost

def coordinateLoop (i : Fin 6) (body : Code) : Code :=
  .seq (copyWidth i)
    (.seq (UnaryForPrograms.forCmd (ports i) (bodyWithIncrement i body)) (clearCoordinate i))

def loopBudget (cost : ℕ → ℕ) (b : ℕ) : ℕ :=
  budgetSum (fun k => cost k + 2) 0 b + 11 * b + 10

/-- The complete coordinate controller restores every non-output stack.
Its statement records actual callback evaluations via the unary-loop theorem. -/
theorem coordinateLoop_eval (i : Fin 6) (body : Code) (step : OutputStep)
    (cost : ℕ → ℕ) (d : Data) (spec : CallbackSpec i body step cost d)
    (hc : d.stacks (coordinate i) = []) (hr : d.stacks (remaining i) = [])
    (hs : d.stacks 2 = []) :
    ∃ n e, Eval (coordinateLoop i body) n d e ∧
      e.stacks = Function.update d.stacks 1 (foldOutput step (d.stacks 0).length (d.stacks 1)) ∧
      n ≤ loopBudget cost (d.stacks 0).length := by
  have hi0 : Invariant i step d d 0 (copiedWidth i d) := by
    constructor
    · simpa [copiedWidth, StackRoutines.copyStacks, coordinate_ne_remaining] using hc
    · simp [copiedWidth, StackRoutines.copyStacks, foldOutput, (remaining_ne_one i).symm]
    · exact frame_update (frame_refl i d) (remaining i) _ (by simp) rfl
  have hcount : ((copiedWidth i d).stacks (ports i).counter).length =
      (d.stacks 0).length := by simp [copiedWidth, ports, StackRoutines.copyStacks, hr]
  obtain ⟨costs, n, e, hv, hi, hbudget⟩ :=
    visits_bounded (ports i) (bodyWithIncrement i body)
      (Invariant i step d d) (fun k => cost k + 2) (d.stacks 0).length
      (invariant_stable i step d d) (loop_body_spec i body step cost d d spec)
      ((copiedWidth i d).stacks (ports i).counter) 0 (copiedWidth i d) rfl
      (by simpa using hcount) hi0
  have he := hv.eval
  obtain ⟨hlen, hempty, htime⟩ := hv.bounds
  rw [hcount] at hlen hbudget
  have hclen : (e.stacks (coordinate i)).length = (d.stacks 0).length := by simp [hi.word]
  refine ⟨(7 * (d.stacks 0).length + 5) +
    (n + (2 * (e.stacks (coordinate i)).length + 3)), clearedCoordinate i e,
    (copyWidth_eval i d hs).seq (he.seq (clearCoordinate_eval i e)), ?_, ?_⟩
  · funext j
    by_cases hjc : j = coordinate i
    · subst j
      simp [clearedCoordinate, hc]
    by_cases hjr : j = remaining i
    · subst j
      simpa [clearedCoordinate, (coordinate_ne_remaining i i).symm, hr, ports] using hempty
    by_cases hjo : j = 1
    · subst j
      simpa [clearedCoordinate, (coordinate_ne_one i).symm] using hi.output
    · simpa [clearedCoordinate, hjc, hjo] using hi.frame j hjc hjr hjo
  · dsimp [loopBudget]
    rw [hclen, htime, hlen]
    omega

theorem budgetSum_le_constant (cost : ℕ → ℕ) (start fuel bound : ℕ)
    (h : ∀ i, start ≤ i → i < start + fuel → cost i ≤ bound) :
    budgetSum cost start fuel ≤ fuel * bound := by
  induction fuel generalizing start with
  | zero => simp [budgetSum]
  | succ fuel ih =>
    have hh := h start (by omega) (by omega)
    have ht := ih (start + 1) (by intro i hlo hhi; exact h i (by omega) (by omega))
    simp only [budgetSum]
    nlinarith

theorem loopBudget_le_uniform (cost : ℕ → ℕ) (b B : ℕ)
    (h : ∀ k < b, cost k ≤ B) : loopBudget cost b ≤ b * B + 13 * b + 10 := by
  have hsum := budgetSum_le_constant (fun k => cost k + 2) 0 b (B + 2)
    (by intro k _ hk; exact Nat.add_le_add_right (h k (by omega)) 2)
  dsimp [loopBudget]
  nlinarith

/-- All six nesting decisions are fixed syntax. The master width is stack 0;
coordinate stacks 3,...,8 follow row, column, then symbol order. -/
def nest : List (Fin 6) → Code → Code
  | [], leaf => leaf
  | i :: rest, leaf => coordinateLoop i (nest rest leaf)

def sixCoordinates (leaf : Code) : Code := nest [0, 1, 2, 3, 4, 5] leaf


def allCoordinates : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- Lexicographic six-coordinate tuples, with the symbol's second coordinate
varying fastest. -/
def tuples : List (Fin 6) → ℕ → (Fin 6 → ℕ) → List (Fin 6 → ℕ)
  | [], _, values => [values]
  | i :: rest, b, values =>
    (List.range b).flatMap fun k => tuples rest b (Function.update values i k)

theorem length_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hh, ht, Nat.succ_mul]
    omega

theorem tuples_length (is : List (Fin 6)) (b : ℕ) (values : Fin 6 → ℕ) :
    (tuples is b values).length = b ^ is.length := by
  induction is generalizing values with
  | nil => simp [tuples]
  | cons i is ih =>
    rw [tuples, length_flatMap_const _ _ (b ^ is.length) (by intro k _; exact ih _)]
    simp [pow_succ, Nat.mul_comm]

/-- Persistent data for an arbitrary native leaf: only output and the twelve
coordinate/controller stacks are excluded. In particular, stack 15 can hold
the board and stacks 16--39 can be restored leaf workspace. -/
def Context (base d : Data) : Prop :=
  ∀ j, j ≠ 1 → (∀ i, j ≠ coordinate i) → (∀ i, j ≠ remaining i) →
    d.stacks j = base.stacks j

theorem context_refl (d : Data) : Context d d := fun _ _ _ _ => rfl

theorem context_of_frame {base d a : Data} {i : Fin 6}
    (hc : Context base d) (hf : Frame i d a) : Context base a := by
  intro j ho hcoords hrem
  exact (hf j (hcoords i) (hrem i) ho).trans (hc j ho hcoords hrem)

/-- A leaf contract always supplies an actual execution of fixed native
code. Its mathematical output and budget functions are specification only. -/
def LeafSpec (leaf : Code) (leafStep : (Fin 6 → ℕ) → List Bool → List Bool)
    (leafBudget : ℕ → ℕ) (base : Data) : Prop :=
  ∀ M values d, Context base d →
    (∀ j, d.stacks (coordinate j) = unary (values j)) →
    (∀ j, values j ≤ M) →
    (∀ j, values j < (base.stacks 0).length) →
    ∃ n e, n ≤ leafBudget M ∧ Eval leaf n d e ∧
      e.stacks = Function.update d.stacks 1 (leafStep values (d.stacks 1))

def nestedWith (leafStep : (Fin 6 → ℕ) → List Bool → List Bool) :
    List (Fin 6) → ℕ → (Fin 6 → ℕ) → List Bool → List Bool
  | [], _, values, out => leafStep values out
  | i :: rest, b, values, out =>
    foldOutput (fun k => nestedWith leafStep rest b (Function.update values i k)) b out

def withBudget (leafBudget : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, M => leafBudget M
  | depth + 1, b, M => b * withBudget leafBudget depth b (M + b) + 13 * b + 10

theorem withBudget_mono (leafBudget : ℕ → ℕ) (hm : Monotone leafBudget)
    (depth b M M' : ℕ) (h : M ≤ M') :
    withBudget leafBudget depth b M ≤ withBudget leafBudget depth b M' := by
  induction depth generalizing M M' with
  | zero => exact hm h
  | succ depth ih =>
    have hh := Nat.mul_le_mul_left b (ih (M + b) (M' + b) (by omega))
    simp only [withBudget]
    omega

/-- General native iterator theorem, suitable for a leaf that computes
candidate indices, reads the board, and emits an incidence mask. The leaf
may overwrite all eight registers, but restores all non-output stacks. -/
theorem nest_eval_with (leaf : Code)
    (leafStep : (Fin 6 → ℕ) → List Bool → List Bool) (leafBudget : ℕ → ℕ)
    (hm : Monotone leafBudget) (base : Data) (spec : LeafSpec leaf leafStep leafBudget base)
    (is : List (Fin 6)) (hn : is.Nodup) (b M : ℕ) (values : Fin 6 → ℕ) (d : Data)
    (hcontext : Context base d) (hwidth : (d.stacks 0).length = b) (hs : d.stacks 2 = [])
    (hv : ∀ j, d.stacks (coordinate j) = unary (values j))
    (hzero : ∀ j ∈ is, values j = 0)
    (hrem : ∀ j ∈ is, d.stacks (remaining j) = [])
    (hM : ∀ j, values j ≤ M)
    (hvalid : ∀ j, j ∉ is → values j < (base.stacks 0).length) :
    ∃ n e, Eval (nest is leaf) n d e ∧
      e.stacks = Function.update d.stacks 1
        (nestedWith leafStep is b values (d.stacks 1)) ∧
      n ≤ withBudget leafBudget is.length b M := by
  induction is generalizing M values d with
  | nil =>
    obtain ⟨n, e, hn, he, heq⟩ := spec M values d hcontext hv hM (fun j => hvalid j (by simp))
    exact ⟨n, e, he, heq, hn⟩
  | cons i is ih =>
    have hni : i ∉ is := (List.nodup_cons.mp hn).1
    have hnt : is.Nodup := hn.of_cons
    let step : OutputStep := fun k => nestedWith leafStep is b (Function.update values i k)
    let cost : ℕ → ℕ := fun k => withBudget leafBudget is.length b (M + k)
    have hbody : CallbackSpec i (nest is leaf) step cost d := by
      intro k a hk hf hw
      have hva : ∀ j, a.stacks (coordinate j) = unary ((Function.update values i k) j) := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa using hw
        · have hc : coordinate j ≠ coordinate i := coordinate_injective.ne hji
          rw [hf (coordinate j) hc (coordinate_ne_remaining j i) (coordinate_ne_one j), hv j]
          simp [hji]
      have hwa : (a.stacks 0).length = b := by
        rw [hf 0 (coordinate_ne_zero i).symm (remaining_ne_zero i).symm (by decide)]
        exact hwidth
      have hsa : a.stacks 2 = [] :=
        (hf 2 (coordinate_ne_two i).symm (remaining_ne_two i).symm (by decide)).trans hs
      have hza : ∀ j ∈ is, (Function.update values i k) j = 0 := by
        intro j hj
        have hji : j ≠ i := by intro he; subst j; exact hni hj
        simp [hji, hzero j (by simp [hj])]
      have hra : ∀ j ∈ is, a.stacks (remaining j) = [] := by
        intro j hj
        have hji : j ≠ i := by intro he; subst j; exact hni hj
        rw [hf (remaining j) (coordinate_ne_remaining i j).symm
          (remaining_injective.ne hji) (remaining_ne_one j)]
        exact hrem j (by simp [hj])
      have hMa : ∀ j, (Function.update values i k) j ≤ M + k := by
        intro j
        by_cases hji : j = i
        · subst j; simp
        · simp only [Function.update_of_ne hji]
          exact (hM j).trans (Nat.le_add_right M k)
      have hvalidA : ∀ j, j ∉ is →
          (Function.update values i k) j < (base.stacks 0).length := by
        intro j hj
        by_cases hji : j = i
        · subst j
          have hbase : d.stacks 0 = base.stacks 0 := hcontext 0 (by decide)
            (fun l => (coordinate_ne_zero l).symm) (fun l => (remaining_ne_zero l).symm)
          simpa [hbase] using hk
        · simpa [hji] using hvalid j (by simp [hji, hj])
      obtain ⟨n, e, he, heq, ht⟩ := ih hnt (M + k) (Function.update values i k) a
        (context_of_frame hcontext hf) hwa hsa hva hza hra hMa hvalidA
      exact ⟨n, e, ht, he, heq⟩
    have hci : d.stacks (coordinate i) = [] := by
      simpa [hzero i (by simp)] using hv i
    obtain ⟨n, e, he, heq, ht⟩ := coordinateLoop_eval i (nest is leaf) step cost d hbody hci
      (hrem i (by simp)) hs
    refine ⟨n, e, he, ?_, ?_⟩
    · simpa [nestedWith, step, hwidth] using heq
    · rw [hwidth] at ht
      apply ht.trans
      have hbound : ∀ k < b, cost k ≤ withBudget leafBudget is.length b (M + b) := by
        intro k hk
        exact withBudget_mono leafBudget hm is.length b (M + k) (M + b) (by omega)
      simpa [withBudget] using loopBudget_le_uniform cost b
        (withBudget leafBudget is.length b (M + b)) hbound

theorem withBudget_bound (leafBudget : ℕ → ℕ) (hm : Monotone leafBudget)
    (depth b M : ℕ) :
    withBudget leafBudget depth b M ≤
      (b + 1) ^ depth * (leafBudget (M + depth * b) + 23 * depth) := by
  induction depth generalizing M with
  | zero => simp [withBudget]
  | succ depth ih =>
    have hi := Nat.mul_le_mul_left b (ih (M + b))
    have he : M + b + depth * b = M + (depth + 1) * b := by ring
    rw [he] at hi
    have hp : 1 ≤ (b + 1) ^ depth := Nat.one_le_pow depth (b + 1) (by omega)
    have ho : 13 * b + 10 ≤ 23 * ((b + 1) ^ depth * (b + 1)) := by
      calc
        13 * b + 10 ≤ 23 * (b + 1) := by omega
        _ ≤ 23 * ((b + 1) ^ depth * (b + 1)) := by
          exact Nat.mul_le_mul_left 23 (by simpa using Nat.mul_le_mul_right (b + 1) hp)
    simp only [withBudget, pow_succ]
    calc
      b * withBudget leafBudget depth b (M + b) + 13 * b + 10 ≤
          b * ((b + 1) ^ depth * (leafBudget (M + (depth + 1) * b) + 23 * depth)) +
            23 * ((b + 1) ^ depth * (b + 1)) := by
        simpa [Nat.add_assoc] using Nat.add_le_add hi ho
      _ ≤ (b * ((b + 1) ^ depth * (leafBudget (M + (depth + 1) * b) + 23 * depth)) +
            23 * ((b + 1) ^ depth * (b + 1))) +
            (b + 1) ^ depth * (leafBudget (M + (depth + 1) * b) + 23 * depth) :=
        Nat.le_add_right _ _
      _ = _ := by ring

/-- Six Cartesian loops contribute only a polynomial factor to the proved
native leaf budget. The executable command still has one fixed body. -/
theorem six_with_primitive (leaf : Code)
    (leafStep : (Fin 6 → ℕ) → List Bool → List Bool) (leafBudget : ℕ → ℕ)
    (hm : Monotone leafBudget) (d : Data) (spec : LeafSpec leaf leafStep leafBudget d)
    (b : ℕ) (hwidth : (d.stacks 0).length = b) (hs : d.stacks 2 = [])
    (hc : ∀ j, d.stacks (coordinate j) = [])
    (hr : ∀ j, d.stacks (remaining j) = []) :
    let p := compiled (sixCoordinates leaf) 0 1
    ∃ e : Data,
      Computation.RunsIn (primitive p).step
        (primitiveOverhead p * ((b + 1) ^ 6 * (leafBudget (6 * b) + 138) + 1))
        (primitiveCfg p (d.withPC (some p.entry)))
        (primitiveCfg p (e.withPC none)) ∧
      e.stacks = Function.update d.stacks 1
        (nestedWith leafStep allCoordinates b (fun _ => 0) (d.stacks 1)) := by
  obtain ⟨n, e, he, heq, ht⟩ := nest_eval_with leaf leafStep leafBudget hm d spec
    allCoordinates (by decide) b 0 (fun _ => 0) d (context_refl d) hwidth hs
    (by simpa using hc) (by simp) (fun j _ => hr j) (by simp)
    (by intro j hj; fin_cases j <;> simp [allCoordinates] at hj)
  have hh := compiled_halt_trace he 0 1
  have hb := withBudget_bound leafBudget hm 6 b 0
  change n ≤ withBudget leafBudget 6 b 0 at ht
  refine ⟨e, primitive_execution _ ⟨n + 1, ?_, hh⟩, heq⟩
  simpa using Nat.add_le_add_right (ht.trans hb) 1


/-- Exact mathematical coverage of the native coordinate visits.
Fixed coordinates retain their values; looped coordinates range over `[0,b)`. -/
theorem mem_tuples (is : List (Fin 6)) (hn : is.Nodup) (b : ℕ)
    (values result : Fin 6 → ℕ) :
    result ∈ tuples is b values ↔
      (∀ j ∈ is, result j < b) ∧ (∀ j, j ∉ is → result j = values j) := by
  induction is generalizing values with
  | nil =>
    constructor
    · intro h
      have he : result = values := by simpa [tuples] using h
      subst result
      exact ⟨fun j hj => False.elim (by simpa using hj), fun _ _ => rfl⟩
    · rintro ⟨_, h⟩
      have he : result = values := funext (fun j => h j (by simp))
      simpa [tuples] using he
  | cons i is ih =>
    have hni : i ∉ is := (List.nodup_cons.mp hn).1
    have hnt : is.Nodup := hn.of_cons
    constructor
    · intro h
      obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp h
      obtain ⟨hvalid, hframe⟩ := (ih hnt (Function.update values i k)).mp hr
      have hi : result i = k := by simpa using hframe i hni
      constructor
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hi]
          exact List.mem_range.mp hk
        · exact hvalid j hj
      · intro j hj
        have hji : j ≠ i := by intro hji; subst j; exact hj (by simp)
        have hjs : j ∉ is := by intro hjs; exact hj (by simp [hjs])
        simpa [hji] using hframe j hjs
    · rintro ⟨hvalid, hframe⟩
      apply List.mem_flatMap.mpr
      refine ⟨result i, List.mem_range.mpr (hvalid i (by simp)), ?_⟩
      apply (ih hnt (Function.update values i (result i))).mpr
      constructor
      · intro j hj
        exact hvalid j (by simp [hj])
      · intro j hj
        by_cases hji : j = i
        · subst j; simp
        · simpa [hji] using hframe j (by simp [hji, hj])

theorem mem_allCoordinates (i : Fin 6) : i ∈ allCoordinates := by
  fin_cases i <;> simp [allCoordinates]

/-- The native visits cover exactly the valid Sudoku coordinate tuples,
including the empty case `b=0`. Their count is given by `tuples_length`. -/
theorem tuple_coverage (b : ℕ) (result : Fin 6 → ℕ) :
    result ∈ tuples allCoordinates b (fun _ => 0) ↔ ∀ i, result i < b := by
  rw [mem_tuples allCoordinates (by decide)]
  constructor
  · intro h i
    exact h.1 i (mem_allCoordinates i)
  · intro h
    exact ⟨fun i _ => h i, fun i hi => False.elim (hi (mem_allCoordinates i))⟩


/-- Observation of the actual coordinate order as an ordinary left fold. -/
theorem foldOutput_eq_foldl (step : OutputStep) (b : ℕ) (out : List Bool) :
    foldOutput step b out = (List.range b).foldl (fun acc k => step k acc) out := by
  induction b with
  | zero => simp [foldOutput]
  | succ b ih => simp [foldOutput, ih, List.range_succ, List.foldl_append]

theorem nestedWith_eq_foldl
    (leafStep : (Fin 6 → ℕ) → List Bool → List Bool)
    (is : List (Fin 6)) (b : ℕ) (values : Fin 6 → ℕ) (out : List Bool) :
    nestedWith leafStep is b values out =
      (tuples is b values).foldl (fun acc value => leafStep value acc) out := by
  induction is generalizing values out with
  | nil => simp [nestedWith, tuples]
  | cons i is ih =>
    rw [nestedWith, foldOutput_eq_foldl, tuples, List.foldl_flatMap]
    congr 1
    funext acc k
    exact ih _ _

end Sudoku.SudokuCandidateIteratorProgram
