import OAI.Algorithms.SubexponentialSAT.UnaryForPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
Fixed native three-coordinate loops for canonical clause enumeration. The unary width
word is runtime data. Each coordinate loop copies that word, calls its fixed
body once per coordinate, advances its actual unary coordinate stack, and
physically clears the coordinate and countdown workspace on return.
-/

namespace Sudoku.CanonicalTripleLoops

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open CounterForPrograms (budgetSum)

abbrev Data := State 15 40
abbrev Code := Cmd 15 40
abbrev unary (n : ℕ) : List Bool := List.replicate n true

def coordinate (i : Fin 3) : Fin 40 := ⟨3 + i.val, by omega⟩
def remaining (i : Fin 3) : Fin 40 := ⟨9 + i.val, by omega⟩

theorem coordinate_ne_remaining (i j : Fin 3) : coordinate i ≠ remaining j := by
  intro h
  have := congrArg Fin.val h
  simp only [coordinate, remaining] at this
  omega

theorem coordinate_injective : Function.Injective coordinate := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [coordinate] using this

theorem remaining_injective : Function.Injective remaining := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [remaining] using this

@[simp] theorem coordinate_ne_zero (i : Fin 3) : coordinate i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [coordinate] at this
@[simp] theorem coordinate_ne_one (i : Fin 3) : coordinate i ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp [coordinate] at this; omega
@[simp] theorem coordinate_ne_two (i : Fin 3) : coordinate i ≠ 2 := by
  intro h; have := congrArg Fin.val h; simp [coordinate] at this; omega
@[simp] theorem remaining_ne_zero (i : Fin 3) : remaining i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [remaining] at this
@[simp] theorem remaining_ne_one (i : Fin 3) : remaining i ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp [remaining] at this; omega
@[simp] theorem remaining_ne_two (i : Fin 3) : remaining i ≠ 2 := by
  intro h; have := congrArg Fin.val h; simp [remaining] at this; omega

abbrev atom (a : StructuredProgram.Atom 15 40) : Code := .base (.atom a)

def push (target : Fin 40) (bit : Bool) : Code :=
  .seq (atom (.set 0 bit)) (atom (.push target 0))

def pushed (target : Fin 40) (bit : Bool) (d : Data) : Data :=
  ⟨Function.update d.regs 0 bit, Function.update d.stacks target (bit :: d.stacks target)⟩

theorem push_eval (target : Fin 40) (bit : Bool) (d : Data) :
    Eval (push target bit) 2 d (pushed target bit d) := by
  exact (Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 15) bit) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (.push target (0 : Fin 15)) _))

def copyWidth (i : Fin 3) : Code :=
  .call (StackRoutines.copyProgram 0 (remaining i) 2 0 1)

def copiedWidth (i : Fin 3) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 0 (remaining i) d.stacks⟩

theorem copyWidth_eval (i : Fin 3) (d : Data) (htmp : d.stacks 2 = []) :
    Eval (copyWidth i) (7 * (d.stacks 0).length + 5) d (copiedWidth i d) := by
  apply Eval.call
  exact ListRegisterProgram.copy_run 0 (remaining i) 2 0 1
    (remaining_ne_zero i).symm (by decide) (remaining_ne_two i).symm (by decide)
    d.regs d.stacks htmp

def clearCoordinate (i : Fin 3) : Code :=
  .call (StackRoutines.clearProgram (coordinate i) 0 1)

def clearedCoordinate (i : Fin 3) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks (coordinate i) []⟩

theorem clearCoordinate_eval (i : Fin 3) (d : Data) :
    Eval (clearCoordinate i) (2 * (d.stacks (coordinate i)).length + 3)
      d (clearedCoordinate i d) :=
  .call _ (ListRegisterProgram.clear_run (coordinate i) 0 1 d.regs d.stacks)

def ports (i : Fin 3) : UnaryForPrograms.Ports 15 40 := ⟨remaining i, 0, 1⟩

def Frame (i : Fin 3) (base d : Data) : Prop :=
  ∀ j, j ≠ coordinate i → j ≠ remaining i → j ≠ 1 → d.stacks j = base.stacks j

theorem frame_refl (i : Fin 3) (d : Data) : Frame i d d := fun _ _ _ _ => rfl

theorem frame_update {i : Fin 3} {base a b : Data} (h : Frame i base a)
    (target : Fin 40) (word : List Bool)
    (ht : target = coordinate i ∨ target = remaining i ∨ target = 1)
    (he : b.stacks = Function.update a.stacks target word) : Frame i base b := by
  intro j hc hr ho
  have hj : j ≠ target := by rcases ht with rfl | rfl | rfl <;> assumption
  rw [he, Function.update_of_ne hj]
  exact h j hc hr ho

abbrev OutputStep := ℕ → List Bool → List Bool

def CallbackSpec (i : Fin 3) (body : Code) (step : OutputStep)
    (cost : ℕ → ℕ) (base : Data) : Prop :=
  ∀ k d, k < (base.stacks 0).length → Frame i base d → d.stacks (coordinate i) = unary k →
    ∃ n e, n ≤ cost k ∧ Eval body n d e ∧
      e.stacks = Function.update d.stacks 1 (step k (d.stacks 1))

def foldOutput (step : OutputStep) : ℕ → List Bool → List Bool
  | 0, out => out
  | k + 1, out => step k (foldOutput step k out)

def bodyWithIncrement (i : Fin 3) (body : Code) : Code :=
  .seq body (push (coordinate i) true)

structure Invariant (i : Fin 3) (step : OutputStep) (base start : Data)
    (k : ℕ) (d : Data) : Prop where
  word : d.stacks (coordinate i) = unary k
  output : d.stacks 1 = foldOutput step k (start.stacks 1)
  frame : Frame i base d

theorem invariant_stable (i : Fin 3) (step : OutputStep) (base start : Data) :
    UnaryForPrograms.FrameStable (ports i) (Invariant i step base start) := by
  intro k a b hab hi
  refine ⟨(hab _ (coordinate_ne_remaining i i)).symm.trans hi.word,
    (hab 1 (remaining_ne_one i).symm).symm.trans hi.output, ?_⟩
  intro j hc hr ho
  exact (hab j hr).symm.trans (hi.frame j hc hr ho)

theorem loop_body_spec (i : Fin 3) (body : Code) (step : OutputStep) (cost : ℕ → ℕ)
    (base start : Data) (spec : CallbackSpec i body step cost base) :
    ∀ k, k < (base.stacks 0).length → ∀ d, Invariant i step base start k d →
      ∃ n e, n ≤ cost k + 2 ∧ Eval (bodyWithIncrement i body) n d e ∧
        e.stacks (remaining i) = d.stacks (remaining i) ∧
        Invariant i step base start (k + 1) e := by
  intro k hk d hi
  obtain ⟨n, e, hn, he, heq⟩ := spec k d hk hi.frame hi.word
  refine ⟨n + 2, pushed (coordinate i) true e, Nat.add_le_add_right hn 2,
    he.seq (push_eval _ _ _), ?_, ?_⟩
  · simp [pushed, heq, (coordinate_ne_remaining i i).symm]
  · constructor
    · simp [pushed, heq, hi.word, List.replicate_succ]
    · simp [pushed, heq, hi.output, foldOutput, (coordinate_ne_one i).symm]
    · exact frame_update (frame_update hi.frame 1 _ (by simp) heq)
        (coordinate i) _ (by simp) rfl

/-- The bounded visit proof records exactly the real callbacks. In particular,
no callback contract is demanded at a coordinate outside the runtime range. -/
theorem visits_bounded (p : UnaryForPrograms.Ports 15 40) (body : Code)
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

def coordinateLoop (i : Fin 3) (body : Code) : Code :=
  .seq (copyWidth i)
    (.seq (UnaryForPrograms.forCmd (ports i) (bodyWithIncrement i body)) (clearCoordinate i))

def loopBudget (cost : ℕ → ℕ) (b : ℕ) : ℕ :=
  budgetSum (fun k => cost k + 2) 0 b + 11 * b + 10

/-- The complete coordinate controller restores every non-output stack.
Its statement records actual callback evaluations via the unary-loop theorem. -/
theorem coordinateLoop_eval (i : Fin 3) (body : Code) (step : OutputStep)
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

theorem frame_coordinate {i j : Fin 3} {a b : Data} (h : Frame i a b)
    (hne : j ≠ i) : b.stacks (coordinate j) = a.stacks (coordinate j) :=
  h _ (fun he => hne (coordinate_injective he))
    (coordinate_ne_remaining j i) (coordinate_ne_one j)

theorem frame_remaining {i j : Fin 3} {a b : Data} (h : Frame i a b)
    (hne : j ≠ i) : b.stacks (remaining j) = a.stacks (remaining j) :=
  h _ (coordinate_ne_remaining i j).symm
    (fun he => hne (remaining_injective he)) (remaining_ne_one j)

theorem frame_width {i : Fin 3} {a b : Data} (h : Frame i a b) :
    b.stacks 0 = a.stacks 0 :=
  h _ (coordinate_ne_zero i).symm (remaining_ne_zero i).symm (by decide)

theorem frame_temporary {i : Fin 3} {a b : Data} (h : Frame i a b) :
    b.stacks 2 = a.stacks 2 :=
  h _ (coordinate_ne_two i).symm (remaining_ne_two i).symm (by decide)

/-- The loop budget includes copying the runtime width, every decrement and
increment, every callback, and the final physical clearing of its coordinate. -/
theorem coordinateLoop_uniform (i : Fin 3) (body : Code) (step : OutputStep)
    (W T : ℕ) (d : Data) (hwidth : (d.stacks 0).length = W)
    (spec : CallbackSpec i body step (fun _ => T) d)
    (hc : d.stacks (coordinate i) = []) (hr : d.stacks (remaining i) = [])
    (hs : d.stacks 2 = []) :
    ∃ n e, Eval (coordinateLoop i body) n d e ∧
      e.stacks = Function.update d.stacks 1 (foldOutput step W (d.stacks 1)) ∧
      n ≤ W * T + 13 * W + 10 := by
  obtain ⟨n, e, he, hstacks, hn⟩ := coordinateLoop_eval i body step (fun _ => T) d
    spec hc hr hs
  rw [hwidth] at hstacks hn
  exact ⟨n, e, he, hstacks, hn.trans
    (loopBudget_le_uniform (fun _ => T) W T (by intro k hk; exact le_rfl))⟩

/-- The only mutable stacks between nested callbacks are the three unary
coordinates, the three countdowns, and the output accumulator. -/
def AllFrame (base d : Data) : Prop :=
  ∀ j, j ≠ coordinate 0 → j ≠ coordinate 1 → j ≠ coordinate 2 →
    j ≠ remaining 0 → j ≠ remaining 1 → j ≠ remaining 2 →
    j ≠ 1 → d.stacks j = base.stacks j

def Ready (d : Data) : Prop :=
  (∀ i : Fin 3, d.stacks (coordinate i) = [] ∧ d.stacks (remaining i) = []) ∧
    d.stacks 2 = []

abbrev TripleStep := ℕ → ℕ → ℕ → List Bool → List Bool

/-- This is an execution contract for the fixed leaf command. It records
actual `Eval` derivations, and will be discharged by the concrete comparator,
query builder, membership scan, and emission composition. -/
def LeafSpec (leaf : Code) (step : TripleStep) (W T : ℕ) (base : Data) : Prop :=
  ∀ a b c d, a < W → b < W → c < W → AllFrame base d →
    d.stacks (coordinate 0) = unary a →
    d.stacks (coordinate 1) = unary b →
    d.stacks (coordinate 2) = unary c →
    ∃ n e, n ≤ T ∧ Eval leaf n d e ∧
      e.stacks = Function.update d.stacks 1 (step a b c (d.stacks 1))

def tripleFold (step : TripleStep) (W : ℕ) (out : List Bool) : List Bool :=
  foldOutput (fun a => foldOutput (fun b => foldOutput (step a b) W) W) W out

def threeCoordinates (leaf : Code) : Code :=
  coordinateLoop 0 (coordinateLoop 1 (coordinateLoop 2 leaf))

def tripleBudget (W T : ℕ) : ℕ :=
  W ^ 3 * T + (W ^ 2 + W + 1) * (13 * W + 10)

/-- Three fixed nested unary controllers visit ascending coordinates and
restore all iteration workspace. No list operation in this theorem is a
machine instruction: the list fold specifies the result of the actual trace. -/
theorem threeCoordinates_eval (leaf : Code) (step : TripleStep) (W T : ℕ)
    (d : Data) (hwidth : (d.stacks 0).length = W) (hr : Ready d)
    (spec : LeafSpec leaf step W T d) :
    ∃ n e, Eval (threeCoordinates leaf) n d e ∧
      e.stacks = Function.update d.stacks 1 (tripleFold step W (d.stacks 1)) ∧
      n ≤ tripleBudget W T := by
  let innerCost := W * T + 13 * W + 10
  let middleCost := W * innerCost + 13 * W + 10
  have outerSpec : CallbackSpec 0 (coordinateLoop 1 (coordinateLoop 2 leaf))
      (fun a => foldOutput (fun b => foldOutput (step a b) W) W)
      (fun _ => middleCost) d := by
    intro a da ha hfa hca
    have hawidth : (da.stacks 0).length = W :=
      (congrArg List.length (frame_width hfa)).trans hwidth
    have haW : a < W := by simpa only [hwidth] using ha
    have middleSpec : CallbackSpec 1 (coordinateLoop 2 leaf)
        (fun b => foldOutput (step a b) W) (fun _ => innerCost) da := by
      intro b db hb hfb hcb
      have hbwidth : (db.stacks 0).length = W :=
        (congrArg List.length (frame_width hfb)).trans hawidth
      have hbW : b < W := by simpa only [hawidth] using hb
      have innerSpec : CallbackSpec 2 leaf (step a b) (fun _ => T) db := by
        intro c dc hc hfc hcc
        have hcW : c < W := by simpa only [hbwidth] using hc
        have hframe : AllFrame d dc := by
          intro j h0 h1 h2 r0 r1 r2 ho
          exact (hfc j h2 r2 ho).trans ((hfb j h1 r1 ho).trans (hfa j h0 r0 ho))
        have hcoordA : dc.stacks (coordinate 0) = unary a :=
          (frame_coordinate hfc (by decide)).trans
            ((frame_coordinate hfb (by decide)).trans hca)
        have hcoordB : dc.stacks (coordinate 1) = unary b :=
          (frame_coordinate hfc (by decide)).trans hcb
        exact spec a b c dc haW hbW hcW hframe hcoordA hcoordB hcc
      have hcoordC : db.stacks (coordinate 2) = [] :=
        (frame_coordinate hfb (by decide)).trans
          ((frame_coordinate hfa (by decide)).trans (hr.1 2).1)
      have hremainingC : db.stacks (remaining 2) = [] :=
        (frame_remaining hfb (by decide)).trans
          ((frame_remaining hfa (by decide)).trans (hr.1 2).2)
      have htemp : db.stacks 2 = [] :=
        (frame_temporary hfb).trans ((frame_temporary hfa).trans hr.2)
      obtain ⟨n, e, he, hstacks, hn⟩ := coordinateLoop_uniform 2 leaf (step a b)
        W T db hbwidth innerSpec hcoordC hremainingC htemp
      exact ⟨n, e, hn, he, hstacks⟩
    have hcoordB : da.stacks (coordinate 1) = [] :=
      (frame_coordinate hfa (by decide)).trans (hr.1 1).1
    have hremainingB : da.stacks (remaining 1) = [] :=
      (frame_remaining hfa (by decide)).trans (hr.1 1).2
    have htemp : da.stacks 2 = [] := (frame_temporary hfa).trans hr.2
    obtain ⟨n, e, he, hstacks, hn⟩ := coordinateLoop_uniform 1 (coordinateLoop 2 leaf)
      (fun b => foldOutput (step a b) W) W innerCost da hawidth middleSpec
      hcoordB hremainingB htemp
    exact ⟨n, e, hn, he, hstacks⟩
  obtain ⟨n, e, he, hstacks, hn⟩ := coordinateLoop_uniform 0
    (coordinateLoop 1 (coordinateLoop 2 leaf))
    (fun a => foldOutput (fun b => foldOutput (step a b) W) W) W middleCost d hwidth
    outerSpec (hr.1 0).1 (hr.1 0).2 hr.2
  refine ⟨n, e, he, hstacks, ?_⟩
  have hbudget : W * middleCost + 13 * W + 10 = tripleBudget W T := by
    dsimp [middleCost, innerCost, tripleBudget]
    ring
  exact hbudget ▸ hn

/-- The final stack equation in `threeCoordinates_eval` entails physical
restoration of all three coordinate and all three countdown stacks. -/
theorem ready_after {d e : Data} {out : List Bool} (hr : Ready d)
    (he : e.stacks = Function.update d.stacks 1 out) : Ready e := by
  constructor
  · intro i
    simpa [he, coordinate_ne_one, remaining_ne_one] using hr.1 i
  · simpa [he] using hr.2

theorem foldOutput_eq_foldl (step : OutputStep) (W : ℕ) (out : List Bool) :
    foldOutput step W out = (List.range W).foldl (fun out k => step k out) out := by
  induction W with
  | zero => rfl
  | succ W ih => simp [foldOutput, List.range_succ, List.foldl_append, ih]

def triples (W : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range W).flatMap fun a =>
    (List.range W).flatMap fun b =>
      (List.range W).map fun c => (a, b, c)

/-- The physical nesting is the lexicographic product of the three ranges. -/
theorem tripleFold_eq_foldl (step : TripleStep) (W : ℕ) (out : List Bool) :
    tripleFold step W out =
      (triples W).foldl (fun out t => step t.1 t.2.1 t.2.2 out) out := by
  simp only [tripleFold, triples, foldOutput_eq_foldl, List.foldl_flatMap, List.foldl_map]

theorem mem_triples (W a b c : ℕ) :
    (a, b, c) ∈ triples W ↔ a < W ∧ b < W ∧ c < W := by
  simp [triples, List.mem_flatMap, List.mem_map]

theorem length_triples (W : ℕ) : (triples W).length = W ^ 3 := by
  simp [triples, List.length_flatMap, Nat.pow_succ, Nat.mul_assoc]

end Sudoku.CanonicalTripleLoops

