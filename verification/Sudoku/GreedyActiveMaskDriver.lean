import Sudoku.GreedyActiveProgram
import Sudoku.GreedyActiveMaskProgram
import Sudoku.GreedyContainers
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# Fixed-control active-mask construction

The outer machine has ten Boolean registers and sixteen stacks. Its vertex
counter, the incidence masks and the family are runtime data. In particular,
neither its finite control nor its register set grows with the ground set.
-/

namespace Sudoku.GreedyActiveMaskDriver

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := StructuredProgram.State 10 16
abbrev Code := Cmd 10 16

abbrev atom (a : StructuredProgram.Atom 10 16) : Code := .base (.atom a)

/- Keep arithmetic proofs separate from the large concrete program states.
This also makes each inequality independent of the execution proof terms. -/
private theorem prepare_budget (m k t : ℕ) (hk : k < m) (ht : t ≤ 8 * (m + 1)) :
    (7 * m + 5) + ((7 * k + 5) + (t + ((7 * m + 5) + (2 * m + 3)))) ≤
      40 * (m + 1) := by omega

private theorem width_budget (m r : ℕ) :
    m + 1 ≤ (m + 1) ^ 2 * (r + 1) := by
  have hsq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
  exact hsq.trans (Nat.le_mul_of_pos_right _ (by omega))

private theorem vertex_budget (m r tp tm : ℕ)
    (hp : tp ≤ 40 * (m + 1))
    (hm : tm ≤ 202 * (m + 1) ^ 2 * (r + 1) + 1) :
    tp + (tm + (1 + (2 * m + 3))) ≤ 250 * (m + 1) ^ 2 * (r + 1) := by
  have hw := width_budget m r
  have hpos : 0 < (m + 1) ^ 2 * (r + 1) := by positivity
  nlinarith

private theorem loop_budget (B k tw t : ℕ) (hw : tw ≤ B + 7)
    (ht : t ≤ k * (B + 9) + 1) :
    tw + 1 + t + 1 ≤ (k + 1) * (B + 9) + 1 := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem command_budget (m r t : ℕ)
    (ht : t ≤ m * (250 * (m + 1) ^ 2 * (r + 1) + 9) + 1) :
    1 + (t + (3 * m + 3)) ≤ 300 * (m + 1) ^ 3 * (r + 1) := by
  have hpos : 1 ≤ (m + 1) ^ 2 * (r + 1) :=
    Nat.succ_le_of_lt (show 0 < (m + 1) ^ 2 * (r + 1) by positivity)
  have hmul : m ≤ m * ((m + 1) ^ 2 * (r + 1)) :=
    by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hpos
  nlinarith

def insertionRegs (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩
def insertionStacks : Fin 3 → Fin 16 := ![0, 1, 3]

theorem insertionRegs_injective : Function.Injective insertionRegs := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 10 => x.val) h)

theorem insertionStacks_injective : Function.Injective insertionStacks := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [insertionStacks]

abbrev insertQuery : Code := .call (ProgramLinking.liftProgram
  GreedyActiveProgram.wordProgram insertionRegs insertionStacks)

def inserted (d : Data) (rf : Fin 5 → Bool) (word : List Bool) : Data :=
  ⟨fun i => if h : i.val < 5 then rf ⟨i.val, h⟩ else d.regs i,
    Function.update (Function.update d.stacks 0 word) 3 []⟩

theorem inserted_frame (d : Data) (rf : Fin 5 → Bool) (word : List Bool)
    (i : Fin 10) (hi : 5 ≤ i.val) : (inserted d rf word).regs i = d.regs i := by
  simp [inserted, show ¬i.val < 5 from by omega]

/-- A real call to the insertion routine, with its scratch ports framed. -/
theorem insertQuery_eval {m : ℕ} (s : Finset (Fin m)) (v : Fin m)
    (d : Data) (h0 : d.stacks 0 = GreedyActiveProgram.mask s)
    (h1 : d.stacks 1 = []) (hindex : (d.stacks 3).length = v.val) :
    ∃ t rf, t ≤ 8 * (m + 1) ∧
      Eval insertQuery t d (inserted d rf (GreedyActiveProgram.mask (insert v s))) := by
  obtain ⟨rf, t, ht, hr⟩ := GreedyActiveProgram.insert_mask_run s v
    (d.stacks 3) hindex (fun i => d.regs (insertionRegs i))
  let a : StructuredProgram.State 5 3 :=
    ⟨fun i => d.regs (insertionRegs i),
      GreedyActiveProgram.stackWords (GreedyActiveProgram.mask s) (d.stacks 3) []⟩
  let b : StructuredProgram.State 5 3 :=
    ⟨rf, GreedyActiveProgram.stackWords (GreedyActiveProgram.mask (insert v s)) [] []⟩
  have ha : embedState insertionRegs insertionStacks d a = d := by
    apply embedState_eq insertionRegs insertionStacks insertionRegs_injective
      insertionStacks_injective d d a
    · intro i; rfl
    · intro i
      fin_cases i <;> simp [insertionStacks, a, GreedyActiveProgram.stackWords, h0, h1]
    · intro i hi; rfl
    · intro i hi; rfl
  have hb : embedState insertionRegs insertionStacks d b =
      inserted d rf (GreedyActiveProgram.mask (insert v s)) := by
    apply embedState_eq insertionRegs insertionStacks insertionRegs_injective
      insertionStacks_injective
    · intro i
      simp [inserted, insertionRegs, b]
    · intro i
      fin_cases i <;> simp [inserted, insertionStacks, b, GreedyActiveProgram.stackWords, h1]
    · intro i hi
      have hn : ¬i.val < 5 := by
        intro h
        apply hi
        exact ⟨⟨i.val, h⟩, rfl⟩
      simp [inserted, hn]
    · intro i hi
      have h0' : i ≠ 0 := by intro h; apply hi; exact ⟨0, by simpa [h, insertionStacks]⟩
      have h3' : i ≠ 3 := by intro h; apply hi; exact ⟨2, by simpa [h, insertionStacks]⟩
      simp [inserted, h0', h3']
  have h := eval_call_lifted GreedyActiveProgram.wordProgram insertionRegs insertionStacks d
    insertionRegs_injective insertionStacks_injective (a := a) (b := b) hr
  rw [ha, hb] at h
  exact ⟨t, rf, ht, h⟩

def memberStacks (i : Fin 10) : Fin 16 := ⟨i.val, by omega⟩

theorem memberStacks_injective : Function.Injective memberStacks := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 16 => x.val) h)

def memberSource (d : Data) : GreedyActiveMaskProgram.Data :=
  ⟨d.regs, fun i => d.stacks (memberStacks i)⟩

def membershipProgram := StructuredCalls.compiled GreedyActiveMaskProgram.activeCommand
  (9 : Fin 10) 1

abbrev membership : Code := .call (ProgramLinking.liftProgram membershipProgram id memberStacks)

theorem membership_eval {m : ℕ} (accepted rejected : Finset (Fin m)) (v : Fin m)
    (family : List (Finset (Fin m))) (d : Data)
    (hfamily : d.stacks 9 = Encoding.encodeList id (family.map GreedyActiveMaskProgram.record))
    (hquery : d.stacks 2 = GreedyActiveMaskProgram.mask (insert v accepted))
    (hr : GreedyActiveMaskProgram.Ready (memberSource d))
    (ha : d.regs 7 = decide (v ∉ accepted))
    (hb : d.regs 8 = decide (v ∉ rejected)) :
    ∃ t rf, t ≤ 202 * (m + 1) ^ 2 * (family.length + 1) + 1 ∧
      Eval membership t d ⟨rf, d.stacks⟩ ∧
      rf 4 = decide (v ∉ accepted ∧ v ∉ rejected ∧ insert v accepted ∈ family) ∧
      (∀ i : Fin 10, 7 ≤ i.val → rf i = d.regs i) := by
  obtain ⟨t, rf, he, hv, hregs, ht⟩ := GreedyActiveMaskProgram.active_eval accepted rejected v
    family (memberSource d) hfamily hquery hr ha hb
  have hs := compiled_halt_trace he (9 : Fin 10) 1
  have hstart : embedState id memberStacks d (memberSource d) = d := by
    apply embedState_eq id memberStacks Function.injective_id memberStacks_injective
    · intro i; rfl
    · intro i; rfl
    · intro i hi; rfl
    · intro i hi; rfl
  have hend : embedState id memberStacks d
      (⟨rf, (memberSource d).stacks⟩ : GreedyActiveMaskProgram.Data) =
      (⟨rf, d.stacks⟩ : Data) := by
    apply embedState_eq id memberStacks Function.injective_id memberStacks_injective
    · intro i; rfl
    · intro i; rfl
    · intro i hi
      exact False.elim (hi ⟨i, rfl⟩)
    · intro i hi; rfl
  have h := eval_call_lifted membershipProgram id memberStacks d
    Function.injective_id memberStacks_injective hs
  rw [hstart, hend] at h
  exact ⟨t + 1, rf, Nat.add_le_add_right ht 1, h, hv, hregs⟩

abbrev copy (src dst : Fin 16) : Code := .call (StackRoutines.copyProgram src dst 8 0 1)
abbrev clear (src : Fin 16) : Code := .call (StackRoutines.clearProgram src 0 1)

def cleared (src : Fin 16) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks src []⟩

theorem clear_eval (src : Fin 16) (d : Data) :
    Eval (clear src) (2 * (d.stacks src).length + 3) d (cleared src d) :=
  .call _ (ListRegisterProgram.clear_run src 0 1 d.regs d.stacks)

/-- Scratch stack 2 is the membership query. All six work stacks are empty
between vertex iterations. -/
def Ready (d : Data) : Prop :=
  d.stacks 0 = [] ∧ d.stacks 1 = [] ∧ d.stacks 2 = [] ∧
  d.stacks 3 = [] ∧ d.stacks 4 = [] ∧ d.stacks 8 = []

abbrev prepare : Code := .seq (copy 14 0) (.seq (copy 13 3)
  (.seq insertQuery (.seq (copy 0 2) (clear 0))))

def queryReady (d : Data) (word : List Bool) (rf : Fin 10 → Bool) : Data :=
  ⟨rf, Function.update d.stacks 2 word⟩

theorem prepare_eval {m : ℕ} (accepted : Finset (Fin m)) (v : Fin m) (d : Data)
    (hr : Ready d) (haccepted : d.stacks 14 = GreedyActiveProgram.mask accepted)
    (hindex : (d.stacks 13).length = v.val) :
    ∃ t rf, t ≤ 40 * (m + 1) ∧
      Eval prepare t d (queryReady d (GreedyActiveProgram.mask (insert v accepted)) rf) ∧
      (∀ i : Fin 10, 5 ≤ i.val → rf i = d.regs i) := by
  let d₁ := afterCopy d 14 0 0 1
  let d₂ := afterCopy d₁ 13 3 0 1
  have h₁ := copy_eval d 14 0 8 0 1 (by decide) (by decide) (by decide) (by decide) hr.2.2.2.2.2
  have h₂ := copy_eval d₁ 13 3 8 0 1 (by decide) (by decide) (by decide) (by decide)
    (by simpa [d₁, afterCopy, StackRoutines.copyStacks] using hr.2.2.2.2.2)
  obtain ⟨ti, ri, hti, hi⟩ := insertQuery_eval accepted v d₂
    (by simp [d₂, d₁, afterCopy, StackRoutines.copyStacks, haccepted, hr.1])
    (by simpa [d₂, d₁, afterCopy, StackRoutines.copyStacks] using hr.2.1)
    (by simpa [d₂, d₁, afterCopy, StackRoutines.copyStacks, hr.2.2.2.1] using hindex)
  let d₃ := inserted d₂ ri (GreedyActiveProgram.mask (insert v accepted))
  let d₄ := afterCopy d₃ 0 2 0 1
  let d₅ := cleared 0 d₄
  have h₄ := copy_eval d₃ 0 2 8 0 1 (by decide) (by decide) (by decide) (by decide)
    (by simpa [d₃, inserted, d₂, d₁, afterCopy, StackRoutines.copyStacks] using hr.2.2.2.2.2)
  have h₅ := clear_eval 0 d₄
  have hst : d₅.stacks = Function.update d.stacks 2 (GreedyActiveProgram.mask (insert v accepted)) := by
    funext i
    fin_cases i <;> simp [d₅, d₄, d₃, d₂, d₁, cleared, inserted,
      afterCopy, StackRoutines.copyStacks, hr.1, hr.2.2.1, hr.2.2.2.1]
  have hend : d₅ = queryReady d (GreedyActiveProgram.mask (insert v accepted)) d₅.regs := by
    exact state_ext rfl hst
  have he := h₁.seq (h₂.seq (hi.seq (h₄.seq h₅)))
  change Eval prepare _ d d₅ at he
  rw [hend] at he
  refine ⟨_, d₅.regs, ?_, he, ?_⟩
  · have h14 : (d.stacks 14).length = m := by simp [haccepted]
    have h13 : (d₁.stacks 13).length = v.val := by
      simpa [d₁, afterCopy, StackRoutines.copyStacks] using hindex
    have h30 : (d₃.stacks 0).length = m := by simp [d₃, inserted]
    have h40 : (d₄.stacks 0).length = m := by
      simpa [d₄, afterCopy, StackRoutines.copyStacks] using h30
    rw [h14, h13, h30, h40]
    exact prepare_budget m v.val ti v.isLt hti
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    calc
      d₅.regs i = d₃.regs i := by
        simp [d₅, d₄, cleared, afterCopy, readRegs, h0, h1]
      _ = d₂.regs i := inserted_frame d₂ ri (GreedyActiveProgram.mask (insert v accepted)) i hi
      _ = d.regs i := by simp [d₂, d₁, afterCopy, readRegs, h0, h1]

abbrev groundGate : Code := atom (.band 4 4 9)

def gated (d : Data) : Data :=
  ⟨Function.update d.regs 4 (d.regs 4 && d.regs 9), d.stacks⟩

theorem groundGate_eval (d : Data) : Eval groundGate 1 d (gated d) :=
  .base (.atom _ _)

abbrev checkVertex : Code := .seq prepare (.seq membership (.seq groundGate (clear 2)))

def vertexBit {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) (v : Fin m) : Bool :=
  decide (v ∈ ground ∧ v ∉ accepted ∧ v ∉ rejected ∧ insert v accepted ∈ family)

/-- The complete measured one-vertex computation constructs its query,
scans the encoded family, combines the three eligibility bits, and clears
the query. All stacks, including the original masks and counter, survive. -/
theorem checkVertex_eval {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) (v : Fin m) (d : Data)
    (hr : Ready d)
    (hfamily : d.stacks 9 = Encoding.encodeList id (family.map GreedyActiveMaskProgram.record))
    (haccepted : d.stacks 14 = GreedyActiveProgram.mask accepted)
    (hindex : (d.stacks 13).length = v.val)
    (ha : d.regs 7 = decide (v ∉ accepted))
    (hb : d.regs 8 = decide (v ∉ rejected))
    (hg : d.regs 9 = decide (v ∈ ground)) :
    ∃ t rf, t ≤ 250 * (m + 1) ^ 2 * (family.length + 1) ∧
      Eval checkVertex t d ⟨rf, d.stacks⟩ ∧
      rf 4 = vertexBit ground accepted rejected family v ∧
      (∀ i : Fin 10, 7 ≤ i.val → rf i = d.regs i) := by
  obtain ⟨tp, rp, htp, hp, hpr⟩ := prepare_eval accepted v d hr haccepted hindex
  let p := queryReady d (GreedyActiveProgram.mask (insert v accepted)) rp
  have hready : GreedyActiveMaskProgram.Ready (memberSource p) := by
    rcases hr with ⟨h0, h1, h2, h3, h4, h8⟩
    exact ⟨by simpa [memberSource, memberStacks, p, queryReady] using h0,
      by simpa [memberSource, memberStacks, p, queryReady] using h1,
      by simpa [memberSource, memberStacks, p, queryReady] using h3,
      by simpa [memberSource, memberStacks, p, queryReady] using h4,
      by simpa [memberSource, memberStacks, p, queryReady] using h8⟩
  obtain ⟨tm, rm, htm, hm, hv, hmr⟩ := membership_eval accepted rejected v family p
    (by simpa [p, queryReady] using hfamily)
    (by simp [p, queryReady, GreedyActiveProgram.mask, GreedyActiveMaskProgram.mask])
    hready (by simpa [p, queryReady, hpr 7 (by decide)] using ha)
    (by simpa [p, queryReady, hpr 8 (by decide)] using hb)
  let e : Data := ⟨rm, p.stacks⟩
  let f := cleared 2 (gated e)
  have hlen : ((gated e).stacks 2).length = m := by
    simp [gated, e, p, queryReady]
  have hfstack : f.stacks = d.stacks := by
    funext i
    by_cases h : i = 2
    · subst i; simpa [f, cleared, gated, e, p, queryReady] using hr.2.2.1.symm
    · simp [f, cleared, gated, e, p, queryReady, h]
  have hf : f = (⟨f.regs, d.stacks⟩ : Data) := state_ext rfl hfstack
  have hex := hp.seq (hm.seq ((groundGate_eval e).seq (clear_eval 2 (gated e))))
  change Eval checkVertex _ d f at hex
  rw [hf] at hex
  refine ⟨tp + (tm + (1 + (2 * ((gated e).stacks 2).length + 3))), f.regs,
    ?_, hex, ?_, ?_⟩
  · rw [hlen]
    exact vertex_budget m family.length tp tm htp htm
  · have hg' : rm 9 = decide (v ∈ ground) :=
      (hmr 9 (by decide)).trans ((hpr 9 (by decide)).trans hg)
    simp [f, cleared, readRegs, gated, e, hv, hg', vertexBit,
      Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]
  · intro i hi
    have hi5 : 5 ≤ i.val := (by decide : 5 ≤ 7).trans hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    have h4 : i ≠ 4 := by intro h; subst i; simp at hi
    simpa [f, cleared, readRegs, gated, e, p, queryReady, h0, h1, h4] using
      (hmr i hi).trans (hpr i hi5)

/-- The literal outer loop. The one-bit flags 7--9 survive the complete
membership call. Runtime source masks and the unary counter drive it. -/
abbrev popGround : Code := atom (.pop 12 9 6)
abbrev readEligibility : Code := .seq (atom (.pop 10 7 5))
  (.seq (atom (.bnot 7 7)) (.seq (atom (.pop 11 8 5)) (atom (.bnot 8 8))))
abbrev saveBit : Code := atom (.push 15 4)
abbrev increment : Code := .seq (atom (.set 0 false)) (atom (.push 13 0))
abbrev vertexWork : Code := .seq readEligibility
  (.seq checkVertex (.seq saveBit increment))
abbrev loop : Code := .while 6 (.seq vertexWork popGround)
abbrev reverseOutput : Code := .call (StackRoutines.transferProgram 15 0 0 1)
abbrev command : Code := .seq popGround (.seq loop reverseOutput)

def program := StructuredCalls.compiled command (12 : Fin 16) 0

def popped (d : Data) : Data :=
  ⟨readRegs d.regs 9 6 (d.stacks 12).head?, Function.update d.stacks 12 (d.stacks 12).tail⟩

theorem popGround_eval (d : Data) : Eval popGround 1 d (popped d) :=
  .base (.atom _ _)

def eligibilityState (d : Data) : Data :=
  ⟨Function.update (Function.update
      (readRegs (readRegs d.regs 7 5 (d.stacks 10).head?) 8 5 (d.stacks 11).head?)
      7 (!(d.stacks 10).head?.getD false)) 8 (!(d.stacks 11).head?.getD false),
    Function.update (Function.update d.stacks 10 (d.stacks 10).tail) 11 (d.stacks 11).tail⟩

theorem readEligibility_eval (d : Data) :
    Eval readEligibility 4 d (eligibilityState d) := by
  let a := (StructuredProgram.Atom.pop (r := 10) (s := 16) 10 7 5).eval d
  let b := (StructuredProgram.Atom.bnot (r := 10) (s := 16) 7 7).eval a
  let c := (StructuredProgram.Atom.pop (r := 10) (s := 16) 11 8 5).eval b
  have h₁ := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.pop (r := 10) (s := 16) 10 7 5) d)
  have h₂ := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.bnot (r := 10) (s := 16) 7 7) a)
  have h₃ := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.pop (r := 10) (s := 16) 11 8 5) b)
  have h₄ := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.bnot (r := 10) (s := 16) 8 8) c)
  have h := h₁.seq (h₂.seq (h₃.seq h₄))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [eligibilityState, a, b, c, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg,
      StructuredProgram.State.withPC, execInstr, readRegs]
  · funext i
    fin_cases i <;> simp [eligibilityState, a, b, c, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg,
      StructuredProgram.State.withPC, execInstr]

def savedState (d : Data) : Data :=
  ⟨d.regs, Function.update d.stacks 15 (d.regs 4 :: d.stacks 15)⟩

def incrementedState (d : Data) : Data :=
  ⟨Function.update d.regs 0 false, Function.update d.stacks 13 (false :: d.stacks 13)⟩

theorem saveBit_eval (d : Data) : Eval saveBit 1 d (savedState d) :=
  .base (.atom _ _)

theorem increment_eval (d : Data) : Eval increment 2 d (incrementedState d) :=
  .seq (.base (.atom _ _)) (.base (.atom _ _))

def shiftedStacks (d : Data) (bit : Bool) : Fin 16 → List Bool :=
  Function.update (Function.update
    (Function.update (Function.update d.stacks 10 (d.stacks 10).tail) 11 (d.stacks 11).tail)
    13 (false :: d.stacks 13)) 15 (bit :: d.stacks 15)

theorem vertexWork_eval {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) (v : Fin m) (d : Data)
    (hr : Ready d)
    (hfamily : d.stacks 9 = Encoding.encodeList id (family.map GreedyActiveMaskProgram.record))
    (haccepted : d.stacks 14 = GreedyActiveProgram.mask accepted)
    (hindex : (d.stacks 13).length = v.val)
    (ha : (d.stacks 10).head? = some (decide (v ∈ accepted)))
    (hb : (d.stacks 11).head? = some (decide (v ∈ rejected)))
    (hg : d.regs 9 = decide (v ∈ ground)) :
    ∃ t rf, t ≤ 250 * (m + 1) ^ 2 * (family.length + 1) + 7 ∧
      Eval vertexWork t d ⟨rf, shiftedStacks d (vertexBit ground accepted rejected family v)⟩ := by
  let a := eligibilityState d
  have hready : Ready a := by
    rcases hr with ⟨h0, h1, h2, h3, h4, h8⟩
    simpa [Ready, a, eligibilityState] using And.intro h0 ⟨h1, h2, h3, h4, h8⟩
  obtain ⟨t, rf, ht, he, hv, hregs⟩ := checkVertex_eval ground accepted rejected family v a
    hready (by simpa [a, eligibilityState] using hfamily)
    (by simpa [a, eligibilityState] using haccepted)
    (by simpa [a, eligibilityState] using hindex)
    (by simp [a, eligibilityState, ha])
    (by simp [a, eligibilityState, hb])
    (by simpa [a, eligibilityState, readRegs] using hg)
  let b : Data := ⟨rf, a.stacks⟩
  let e := incrementedState (savedState b)
  have hst : e.stacks = shiftedStacks d (vertexBit ground accepted rejected family v) := by
    funext i
    fin_cases i <;> simp [e, incrementedState, savedState, b, a, eligibilityState,
      shiftedStacks, hv]
  have hend : e = (⟨e.regs, shiftedStacks d (vertexBit ground accepted rejected family v)⟩ : Data) :=
    state_ext rfl hst
  have hex := (readEligibility_eval d).seq (he.seq ((saveBit_eval b).seq
    (increment_eval (savedState b))))
  change Eval vertexWork _ d e at hex
  rw [hend] at hex
  refine ⟨4 + (t + (1 + 2)), e.regs, ?_, hex⟩
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Nat.add_le_add_right ht 7

def Consecutive {m : ℕ} (k : ℕ) (vs : List (Fin m)) : Prop :=
  ∀ i (hi : i < vs.length), (vs[i]).val = k + i

theorem consecutive_head {m : ℕ} (k : ℕ) (v : Fin m) (vs : List (Fin m))
    (h : Consecutive k (v :: vs)) : v.val = k := by
  have hh := h 0 (by simp)
  change v.val = k + 0 at hh
  simpa only [Nat.add_zero] using hh

theorem consecutive_tail {m : ℕ} (k : ℕ) (v : Fin m) (vs : List (Fin m))
    (h : Consecutive k (v :: vs)) : Consecutive (k + 1) vs := by
  intro i hi
  have hh := h (i + 1) (by simpa using hi)
  change (vs[i]).val = k + (i + 1) at hh
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

structure LoopSpec {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) (vs : List (Fin m))
    (index output : List Bool) (d : Data) : Prop where
  ready : Ready d
  familyEncoded : d.stacks 9 = Encoding.encodeList id (family.map GreedyActiveMaskProgram.record)
  acceptedMaster : d.stacks 14 = GreedyActiveProgram.mask accepted
  acceptedRows : d.stacks 10 = vs.map (fun v => decide (v ∈ accepted))
  rejectedRows : d.stacks 11 = vs.map (fun v => decide (v ∈ rejected))
  groundRows : d.stacks 12 = (vs.map (fun v => decide (v ∈ ground))).tail
  counter : d.stacks 13 = index
  out : d.stacks 15 = output
  present : d.regs 6 = !vs.isEmpty
  groundBit : d.regs 9 = ((vs.map (fun v => decide (v ∈ ground))).head?).getD false

/-- All vertex iterations execute the same fixed body. This theorem proves
the loop by its actual Boolean guard and measured body, not by a semantic
oracle for the active set. -/
theorem loop_eval {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) (vs : List (Fin m))
    (index output : List Bool) (d : Data)
    (hc : Consecutive index.length vs)
    (hs : LoopSpec ground accepted rejected family vs index output d) :
    ∃ t e, t ≤ vs.length * (250 * (m + 1) ^ 2 * (family.length + 1) + 9) + 1 ∧
      Eval loop t d e ∧
      LoopSpec ground accepted rejected family []
        (List.replicate vs.length false ++ index)
        ((vs.map (vertexBit ground accepted rejected family)).reverse ++ output) e ∧
      (∀ i : Fin 16, i = 5 ∨ i = 6 ∨ i = 7 → e.stacks i = d.stacks i) := by
  induction vs generalizing index output d with
  | nil =>
    refine ⟨1, d, by simp, .while_false (by simpa using hs.present), ?_, ?_⟩
    · simpa using hs
    · intro i hi; rfl
  | cons v vs ih =>
    have hv : index.length = v.val := (consecutive_head _ _ _ hc).symm
    obtain ⟨tw, rwork, htw, hw⟩ := vertexWork_eval ground accepted rejected family v d
      hs.ready hs.familyEncoded hs.acceptedMaster (by simpa [hs.counter] using hv)
      (by simp [hs.acceptedRows]) (by simp [hs.rejectedRows])
      (by simpa using hs.groundBit)
    let w : Data := ⟨rwork, shiftedStacks d (vertexBit ground accepted rejected family v)⟩
    let next := popped w
    have hn : LoopSpec ground accepted rejected family vs (false :: index)
        (vertexBit ground accepted rejected family v :: output) next := by
      constructor
      · rcases hs.ready with ⟨h0, h1, h2, h3, h4, h8⟩
        simpa [Ready, next, popped, w, shiftedStacks] using And.intro h0 ⟨h1, h2, h3, h4, h8⟩
      · simpa [next, popped, w, shiftedStacks] using hs.familyEncoded
      · simpa [next, popped, w, shiftedStacks] using hs.acceptedMaster
      · simp [next, popped, w, shiftedStacks, hs.acceptedRows]
      · simp [next, popped, w, shiftedStacks, hs.rejectedRows]
      · simp [next, popped, w, shiftedStacks, hs.groundRows]
      · simp [next, popped, w, shiftedStacks, hs.counter]
      · simp [next, popped, w, shiftedStacks, hs.out]
      · cases vs <;> simp [next, popped, w, shiftedStacks, readRegs, hs.groundRows]
      · simp [next, popped, w, shiftedStacks, readRegs, hs.groundRows]
    have hc' : Consecutive (false :: index).length vs := by
      simpa using consecutive_tail _ _ _ hc
    obtain ⟨t, e, ht, he, hlast, hfree⟩ := ih (false :: index)
      (vertexBit ground accepted rejected family v :: output) next hc' hn
    have hb : Eval (.seq vertexWork popGround) (tw + 1) d next :=
      hw.seq (popGround_eval w)
    refine ⟨tw + 1 + t + 1, e, ?_, .while_true (by simpa using hs.present) hb he, ?_, ?_⟩
    · simpa only [List.length_cons] using loop_budget
        (250 * (m + 1) ^ 2 * (family.length + 1)) vs.length tw t htw ht
    · simpa [List.length_cons, List.replicate_succ', List.reverse_cons, List.append_assoc] using hlast
    · intro i hi
      have hf := hfree i hi
      rcases hi with rfl | rfl | rfl <;>
        simpa [next, popped, w, shiftedStacks] using hf

def allVertices (m : ℕ) : List (Fin m) := List.ofFn id

theorem allVertices_consecutive (m : ℕ) : Consecutive 0 (allVertices m) := by
  intro i hi
  simp [allVertices]

theorem allVertices_map {m : ℕ} (s : Finset (Fin m)) :
    (allVertices m).map (fun v => decide (v ∈ s)) = GreedyActiveProgram.mask s := by
  simp [allVertices, GreedyActiveProgram.mask]

theorem active_mask {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) :
    (allVertices m).map (vertexBit ground accepted rejected family) =
      GreedyActiveProgram.mask
        (GreedyContainers.active ground family.toFinset ⟨accepted, rejected⟩) := by
  simp only [allVertices, List.map_ofFn, GreedyActiveProgram.mask]
  congr 1
  funext v
  simp [vertexBit, GreedyContainers.active]

/-- Complete work-buffer postconditions for linking the next fixed driver.
The surviving unary counter is explicit, so its later cleanup is measurable. -/
structure Clean (m : ℕ) (d : Data) : Prop where
  one : d.stacks 1 = []
  two : d.stacks 2 = []
  three : d.stacks 3 = []
  four : d.stacks 4 = []
  eight : d.stacks 8 = []
  ten : d.stacks 10 = []
  eleven : d.stacks 11 = []
  twelve : d.stacks 12 = []
  fifteen : d.stacks 15 = []
  counter : d.stacks 13 = List.replicate m false

/-- The complete outer driver computes exactly the verified container
procedure's active set. Its bound includes each index copy, bit insertion,
family scan, flag read, counter increment, loop guard, and final reversal.
The family and accepted-set master copies are preserved for the next round. -/
theorem command_eval {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) (d : Data)
    (hr : Ready d)
    (hfamily : d.stacks 9 = Encoding.encodeList id (family.map GreedyActiveMaskProgram.record))
    (haccepted : d.stacks 14 = GreedyActiveProgram.mask accepted)
    (ha : d.stacks 10 = GreedyActiveProgram.mask accepted)
    (hb : d.stacks 11 = GreedyActiveProgram.mask rejected)
    (hg : d.stacks 12 = GreedyActiveProgram.mask ground)
    (hindex : d.stacks 13 = []) (hout : d.stacks 15 = []) :
    ∃ t e, t ≤ 300 * (m + 1) ^ 3 * (family.length + 1) ∧
      Eval command t d e ∧
      e.stacks 0 = GreedyActiveProgram.mask
        (GreedyContainers.active ground family.toFinset ⟨accepted, rejected⟩) ∧
      e.stacks 9 = d.stacks 9 ∧ e.stacks 14 = d.stacks 14 ∧ Clean m e ∧
      (∀ i : Fin 16, i = 5 ∨ i = 6 ∨ i = 7 → e.stacks i = d.stacks i) := by
  let p := popped d
  have hp : LoopSpec ground accepted rejected family (allVertices m) [] [] p := by
    constructor
    · rcases hr with ⟨h0, h1, h2, h3, h4, h8⟩
      simpa [Ready, p, popped] using And.intro h0 ⟨h1, h2, h3, h4, h8⟩
    · simpa [p, popped] using hfamily
    · simpa [p, popped] using haccepted
    · simpa [p, popped, allVertices_map] using ha
    · simpa [p, popped, allVertices_map] using hb
    · simp [p, popped, hg, allVertices_map]
    · simpa [p, popped] using hindex
    · simpa [p, popped] using hout
    · rw [← allVertices_map ground] at hg
      simp only [p, popped, readRegs, Function.update_same]
      rw [hg]
      cases allVertices m <;> rfl
    · simp [p, popped, readRegs, hg, allVertices_map]
  obtain ⟨t, e, ht, he, hs, hfree⟩ := loop_eval ground accepted rejected family
    (allVertices m) [] [] p (allVertices_consecutive m) hp
  let f := afterTransfer e 15 0 0 1
  have hf := transfer_eval e 15 0 0 1 (by decide) (by decide)
  have heout : e.stacks 15 =
      ((allVertices m).map (vertexBit ground accepted rejected family)).reverse := by
    simpa using hs.out
  have helen : (e.stacks 15).length = m := by
    simp [heout, allVertices]
  have hex := (popGround_eval d).seq (he.seq hf)
  change Eval command _ d f at hex
  refine ⟨1 + (t + (3 * (e.stacks 15).length + 3)), f, ?_, hex,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [allVertices, List.length_ofFn] at ht
    rw [helen]
    exact command_budget m family.length t ht
  · simp [f, afterTransfer, StackRoutines.transferStacks, heout, hs.ready.1,
      active_mask]
  · simpa [f, afterTransfer, StackRoutines.transferStacks, hfamily] using hs.familyEncoded
  · simpa [f, afterTransfer, StackRoutines.transferStacks, haccepted] using hs.acceptedMaster
  · constructor
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.ready.2.1
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.ready.2.2.1
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.ready.2.2.2.1
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.ready.2.2.2.2.1
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.ready.2.2.2.2.2
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.acceptedRows
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.rejectedRows
    · simpa [f, afterTransfer, StackRoutines.transferStacks] using hs.groundRows
    · simp [f, afterTransfer, StackRoutines.transferStacks]
    · simpa [f, afterTransfer, StackRoutines.transferStacks, allVertices] using hs.counter
  · intro i hi
    have hf := hfree i hi
    rcases hi with rfl | rfl | rfl <;>
      simpa [f, afterTransfer, StackRoutines.transferStacks, p, popped] using hf

/-- The whole fixed active-mask driver executes on the existing primitive
tape machine with a single program-dependent compiler multiplier. -/
theorem primitive_execution {m : ℕ} (ground accepted rejected : Finset (Fin m))
    (family : List (Finset (Fin m))) (d : Data)
    (hr : Ready d)
    (hfamily : d.stacks 9 = Encoding.encodeList id (family.map GreedyActiveMaskProgram.record))
    (haccepted : d.stacks 14 = GreedyActiveProgram.mask accepted)
    (ha : d.stacks 10 = GreedyActiveProgram.mask accepted)
    (hb : d.stacks 11 = GreedyActiveProgram.mask rejected)
    (hg : d.stacks 12 = GreedyActiveProgram.mask ground)
    (hindex : d.stacks 13 = []) (hout : d.stacks 15 = []) :
    ∃ e : Data,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (300 * (m + 1) ^ 3 * (family.length + 1) + 1))
        (primitiveCfg program (d.withPC (some program.entry)))
        (primitiveCfg program (e.withPC none)) ∧
      e.stacks 0 = GreedyActiveProgram.mask
        (GreedyContainers.active ground family.toFinset ⟨accepted, rejected⟩) ∧
      e.stacks 9 = d.stacks 9 ∧ e.stacks 14 = d.stacks 14 ∧ Clean m e ∧
      (∀ i : Fin 16, i = 5 ∨ i = 6 ∨ i = 7 → e.stacks i = d.stacks i) := by
  obtain ⟨t, e, ht, he, h0, h9, h14, hclean, hfree⟩ := command_eval ground accepted rejected family
    d hr hfamily haccepted ha hb hg hindex hout
  refine ⟨e, ?_, h0, h9, h14, hclean, hfree⟩
  exact (StructuredCalls.primitive_execution he 12 0).mono
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1))

end Sudoku.GreedyActiveMaskDriver
