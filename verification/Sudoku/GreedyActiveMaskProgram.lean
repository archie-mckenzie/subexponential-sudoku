import OAI.Algorithms.SubexponentialSAT.SubexpScopeMembershipProgram
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Basic

/-!
# A preserving machine scan for active-row membership

This fixed program copies the encoded family, executes the upstream bitwise
record-membership machine, and clears both work outputs. The original family
and query survive. Its cost includes the copy, every inspected record bit,
and cleanup. Query construction and enumeration of vertices are separate
programs: this module supplies the measured membership component.
-/

namespace Sudoku.GreedyActiveMaskProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 10 10

/-- Stack 2 is the reversed query; stack 9 is the encoded family. -/
def Ready (d : Data) : Prop :=
  d.stacks 0 = [] ∧ d.stacks 1 = [] ∧ d.stacks 3 = [] ∧
    d.stacks 4 = [] ∧ d.stacks 8 = []

abbrev copyFamily : Cmd 10 10 := .call (StackRoutines.copyProgram 9 0 8 0 1)

def copied (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks 0 (d.stacks 9)⟩

theorem copyFamily_eval (d : Data) (h : Ready d) :
    Eval copyFamily (7 * (d.stacks 9).length + 5) d (copied d) := by
  have ht := ListRegisterProgram.copy_run (9 : Fin 10) 0 8 (0 : Fin 10) 1
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h.2.2.2.2
  apply Eval.call
  simpa [copied, ListRegisterProgram.Run, StackRoutines.copyStacks, h.1] using ht

abbrev clear (i : Fin 10) : Cmd 10 10 := .call (StackRoutines.clearProgram i 0 1)

def cleared (i : Fin 10) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks i []⟩

theorem clear_eval (i : Fin 10) (d : Data) :
    Eval (clear i) (2 * (d.stacks i).length + 3) d (cleared i d) :=
  .call _ (ListRegisterProgram.clear_run i 0 1 d.regs d.stacks)

abbrev command : Cmd 10 10 :=
  .seq copyFamily (.seq SubexpScopeMembershipProgram.member
    (.seq (clear 0) (clear 1)))

/-- A fully measured preserving family lookup. No callback trace or answer
is supplied as a premise. Registers 7--9 are available to the outer loop. -/
theorem command_eval (query : List Bool) (records : List (List Bool)) (d : Data)
    (hfamily : d.stacks 9 = Encoding.encodeList id records)
    (hquery : d.stacks 2 = query.reverse) (hr : Ready d) :
    ∃ (t : ℕ) (rf : Fin 10 → Bool),
      Eval command t d ⟨rf, d.stacks⟩ ∧
      rf 4 = decide (query ∈ records) ∧
      (∀ i : Fin 10, 7 ≤ i.val → rf i = d.regs i) ∧
      t ≤ 100 * (query.length + 1) * ((Encoding.encodeList id records).length + 1) := by
  obtain ⟨t, e, he, ht, hf, hlen, hout, hq, hcopy, htmp, hframe, hregs⟩ :=
    SubexpScopeMembershipProgram.member_eval query records (copied d)
      (by simp [copied, hfamily])
      (by simpa [copied] using hr.2.1)
      (by simpa [copied] using hquery)
      (by simpa [copied] using hr.2.2.1)
      (by simpa [copied] using hr.2.2.2.1)
  let e0 := cleared 0 e
  let e1 := cleared 1 e0
  have hcout : e0.stacks 1 = [decide (query ∈ records)] := by
    simpa [e0, cleared] using hout
  have hc1 : Eval (clear 1) 5 e0 e1 := by
    simpa only [hcout, List.length_cons, List.length_nil] using clear_eval 1 e0
  have hstacks : e1.stacks = d.stacks := by
    funext i
    fin_cases i
    · simp [e1, e0, cleared, hr.1]
    · simp [e1, e0, cleared, hr.2.1]
    · simpa [e1, e0, cleared, copied] using hq
    · simp [e1, e0, cleared, hcopy, hr.2.2.1]
    · simp [e1, e0, cleared, htmp, hr.2.2.2.1]
    · simp [e1, e0, cleared, hframe 5 (by decide), copied]
    · simp [e1, e0, cleared, hframe 6 (by decide), copied]
    · simp [e1, e0, cleared, hframe 7 (by decide), copied]
    · simp [e1, e0, cleared, hframe 8 (by decide), copied]
    · simp [e1, e0, cleared, hframe 9 (by decide), copied]
  have hend : e1 = (⟨e1.regs, d.stacks⟩ : Data) :=
    congrArg (StructuredProgram.State.mk e1.regs) hstacks
  have hex := (copyFamily_eval d hr).seq (he.seq ((clear_eval 0 e).seq hc1))
  rw [hend] at hex
  refine ⟨(7 * (d.stacks 9).length + 5) +
    (t + ((2 * (e.stacks 0).length + 3) + 5)), e1.regs, hex, ?_, ?_, ?_⟩
  · simpa [e1, e0, cleared, readRegs] using hf
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    simpa [e1, e0, cleared, readRegs, copied, h0, h1] using hregs i hi
  · rw [hfamily]
    nlinarith

def program := StructuredCalls.compiled command (9 : Fin 10) 1

theorem program_primitive (query : List Bool) (records : List (List Bool)) (d : Data)
    (hfamily : d.stacks 9 = Encoding.encodeList id records)
    (hquery : d.stacks 2 = query.reverse) (hr : Ready d) :
    ∃ rf : Fin 10 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program *
          (100 * (query.length + 1) * ((Encoding.encodeList id records).length + 1) + 1))
        (primitiveCfg program (d.withPC (some program.entry)))
        (primitiveCfg program ((⟨rf, d.stacks⟩ : Data).withPC none)) ∧
      rf 4 = decide (query ∈ records) ∧
      (∀ i : Fin 10, 7 ≤ i.val → rf i = d.regs i) := by
  obtain ⟨t, rf, he, hf, hregs, ht⟩ := command_eval query records d hfamily hquery hr
  have hh := primitive_trace program (compiled_halt_trace he 9 1)
  refine ⟨rf, ?_, hf, hregs⟩
  exact hh.mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1))

/-- Family records are reversed fixed-width masks, so the membership query
port holds the ordinary forward mask. -/
def mask {n : ℕ} (s : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ s))

def record {n : ℕ} (s : Finset (Fin n)) : List Bool := (mask s).reverse

theorem mask_injective {n : ℕ} : Function.Injective (mask (n := n)) := by
  intro a b h
  have he := List.ofFn_injective h
  ext i
  have hi := congrFun he i
  simpa only [decide_eq_decide] using hi

theorem record_injective {n : ℕ} : Function.Injective (record (n := n)) := by
  intro a b h
  apply mask_injective
  exact List.reverse_injective h

theorem record_mem {n : ℕ} (s : Finset (Fin n)) (family : List (Finset (Fin n))) :
    record s ∈ family.map record ↔ s ∈ family := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    exact record_injective he ▸ ha
  · intro h
    exact List.mem_map.mpr ⟨s, h, rfl⟩

theorem records_length {n : ℕ} (family : List (Finset (Fin n))) :
    (Encoding.encodeList id (family.map record)).length =
      (2 * n + 2) * family.length + 1 := by
  induction family with
  | nil => simp [Encoding.encodeList]
  | cons a as ih =>
    simp only [List.map_cons, Encoding.length_encodeList_cons, id_eq,
      record, mask, List.length_reverse, List.length_ofFn, List.length_cons]
    rw [ih]
    ring

/-- The precise canonical-family membership test required for a vertex's
activity. Its full bit cost is quadratic in mask width and linear in family
size. The outer driver supplies the independently constructed query. -/
theorem inserted_member_eval {n : ℕ} (accepted : Finset (Fin n)) (v : Fin n)
    (family : List (Finset (Fin n))) (d : Data)
    (hfamily : d.stacks 9 = Encoding.encodeList id (family.map record))
    (hquery : d.stacks 2 = mask (insert v accepted)) (hr : Ready d) :
    ∃ (t : ℕ) (rf : Fin 10 → Bool),
      Eval command t d ⟨rf, d.stacks⟩ ∧
      rf 4 = decide (insert v accepted ∈ family) ∧
      (∀ i : Fin 10, 7 ≤ i.val → rf i = d.regs i) ∧
      t ≤ 200 * (n + 1) ^ 2 * (family.length + 1) := by
  obtain ⟨t, rf, he, hf, hrs, ht⟩ := command_eval (record (insert v accepted))
    (family.map record) d hfamily (by simpa [record] using hquery) hr
  refine ⟨t, rf, he, ?_, hrs, ?_⟩
  · simpa only [record_mem] using hf
  · simp only [record, mask, List.length_reverse, List.length_ofFn] at ht
    rw [records_length] at ht
    nlinarith

abbrev finish : Cmd 10 10 :=
  .base (.seq (.atom (.band 4 4 7)) (.atom (.band 4 4 8)))

def finished (d : Data) : Data :=
  ⟨Function.update d.regs 4 ((d.regs 4 && d.regs 7) && d.regs 8), d.stacks⟩

theorem finish_eval (d : Data) : Eval finish 2 d (finished d) := by
  let e := (StructuredProgram.Atom.band (s := 10) 4 4 7).eval d
  let f := (StructuredProgram.Atom.band (s := 10) 4 4 8).eval e
  have he : Eval finish 2 d f := .base (.seq (.atom _ _) (.atom _ _))
  have hf : f = finished d := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · rfl
  exact hf ▸ he

abbrev activeCommand : Cmd 10 10 := .seq command finish

def activeProgram := StructuredCalls.compiled activeCommand (9 : Fin 10) 1

private theorem add_two_budget {t B : ℕ} (ht : t ≤ 200 * B) (hB : 0 < B) :
    t + 2 ≤ 202 * B := by omega

/-- Combine the measured membership answer with the two eligibility bits
retained by the caller. The query-building program obtains those bits by
reading the accepted and rejected masks. -/
theorem active_eval {n : ℕ} (accepted rejected : Finset (Fin n)) (v : Fin n)
    (family : List (Finset (Fin n))) (d : Data)
    (hfamily : d.stacks 9 = Encoding.encodeList id (family.map record))
    (hquery : d.stacks 2 = mask (insert v accepted)) (hr : Ready d)
    (ha : d.regs 7 = decide (v ∉ accepted))
    (hb : d.regs 8 = decide (v ∉ rejected)) :
    ∃ (t : ℕ) (rf : Fin 10 → Bool),
      Eval activeCommand t d ⟨rf, d.stacks⟩ ∧
      rf 4 = decide (v ∉ accepted ∧ v ∉ rejected ∧ insert v accepted ∈ family) ∧
      (∀ i : Fin 10, 7 ≤ i.val → rf i = d.regs i) ∧
      t ≤ 202 * (n + 1) ^ 2 * (family.length + 1) := by
  obtain ⟨t, rf, he, hf, hrs, ht⟩ :=
    inserted_member_eval accepted v family d hfamily hquery hr
  let e : Data := ⟨rf, d.stacks⟩
  refine ⟨t + 2, (finished e).regs, he.seq (finish_eval e), ?_, ?_, ?_⟩
  · simp [finished, e, hf, hrs 7 (by decide), hrs 8 (by decide), ha, hb,
      Bool.and_comm, Bool.and_left_comm]
  · intro i hi
    have h4 : i ≠ 4 := by intro h; subst i; simp at hi
    simpa [finished, e, h4] using hrs i hi
  · have hp : 0 < (n + 1) ^ 2 * (family.length + 1) := by positivity
    have ht' : t ≤ 200 * ((n + 1) ^ 2 * (family.length + 1)) := by
      simpa only [Nat.mul_assoc] using ht
    simpa only [Nat.mul_assoc] using add_two_budget ht' hp

end Sudoku.GreedyActiveMaskProgram
