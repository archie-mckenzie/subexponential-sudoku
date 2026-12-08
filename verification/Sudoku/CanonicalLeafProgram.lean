import Sudoku.CanonicalTupleGuardProgram
import Sudoku.CanonicalTupleProgram
import Sudoku.CanonicalMembershipProgram
import Sudoku.CanonicalTripleLoops
import Sudoku.CanonicalClauseEnumeration
import Sudoku.CanonicalDriverSetup

/-!
# The concrete leaf of canonical clause enumeration

Every leaf runs the fixed tuple guard. A valid tuple is physically encoded,
tested by the existing bit-program clause-relation scan, and conditionally
emitted. The execution theorem below instantiates all callbacks with those
programs; it has no assumed native execution or runtime contract.
-/

namespace Sudoku.CanonicalLeafProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open CanonicalClauseData (decoded Valid)

abbrev Data := State 15 40
abbrev Code := Cmd 15 40
def codeClause (C : List ℕ) : List (List Bool) := C.map Encoding.encodeNat
def codeFormula (rows : List (List ℕ)) : List (List (List Bool)) := rows.map codeClause

theorem encodeClause_codeClause (C : List ℕ) :
    ExecClauseRelationScan.encodeClause (codeClause C) =
      Encoding.encodeList Encoding.encodeNat C := by
  induction C with
  | nil => rfl
  | cons x xs ih => simpa [ExecClauseRelationScan.encodeClause, codeClause,
      Encoding.encodeList] using congrArg (fun tail => true :: Encoding.frame (Encoding.encodeNat x) ++ tail) ih

theorem encodeFormula_codeFormula (rows : List (List ℕ)) :
    ExecClauseRelationScan.encodeFormula (codeFormula rows) =
      SerializationWire.bodyFragment rows := by
  induction rows with
  | nil => rfl
  | cons C rows ih =>
    simp only [codeFormula, List.map_cons, ExecClauseRelationScan.encodeFormula,
      Encoding.encodeList, SerializationWire.bodyFragment_cons]
    rw [encodeClause_codeClause]
    simpa [codeFormula, ExecClauseRelationScan.encodeFormula,
      SerializationWire.clauseFragment] using
      congrArg (fun tail => true :: Encoding.frame (Encoding.encodeList Encoding.encodeNat C) ++ tail) ih

theorem clauseSet_codeClause (C : List ℕ) :
    ExecCNF.clauseSet (codeClause C) = C.toFinset.image Encoding.encodeNat := by
  induction C with
  | nil => simp [codeClause, ExecCNF.clauseSet]
  | cons x xs ih =>
    simpa [codeClause, ExecCNF.clauseSet] using
      (congrArg (insert (Encoding.encodeNat x)) ih)

theorem found_eq_contains (rows : List (List ℕ)) (C : List ℕ) :
    CanonicalMembershipProgram.found (codeFormula rows) (codeClause C) =
      CanonicalClauseEnumeration.contains rows C := by
  apply Bool.eq_iff_iff.mpr
  rw [CanonicalMembershipProgram.found_true_iff, CanonicalClauseEnumeration.contains_eq_true]
  simp only [codeFormula, List.mem_map]
  constructor
  · rintro ⟨Q, ⟨row, hr, rfl⟩, he⟩
    rw [clauseSet_codeClause, clauseSet_codeClause] at he
    exact ⟨row, hr, Finset.image_injective Encoding.encodeNat_injective he⟩
  · rintro ⟨row, hr, he⟩
    refine ⟨codeClause row, ⟨row, hr, rfl⟩, ?_⟩
    rw [clauseSet_codeClause, clauseSet_codeClause, he]

def record (C : List ℕ) : List Bool :=
  true :: Encoding.frame (Encoding.encodeList Encoding.encodeNat C)

def step (rows : List (List ℕ)) (a b c : ℕ) (out : List Bool) : List Bool :=
  if Valid a b c then
    if CanonicalClauseEnumeration.contains rows (decoded a b c) then
      (record (decoded a b c)).reverse ++ out
    else out
  else out

theorem membership_output (rows : List (List ℕ)) (C : List ℕ) (out : List Bool) :
    CanonicalMembershipProgram.output (codeFormula rows) (codeClause C) out =
      if CanonicalClauseEnumeration.contains rows C then (record C).reverse ++ out else out := by
  simp only [CanonicalMembershipProgram.output, found_eq_contains,
    encodeClause_codeClause, record]

def leaf : Code := .seq CanonicalTupleGuardProgram.guard
  (.ite 14 (.seq CanonicalTupleProgram.query CanonicalMembershipProgram.command) (.base .skip))

def Ready (d : Data) : Prop :=
  d.stacks 2 = [] ∧ ∀ j : Fin 40, 17 ≤ j.val → j.val ≤ 32 → d.stacks j = []

def leafBound (W bodyLength : ℕ) : ℕ := 10000 * (bodyLength + 1) * (W + 1)

private theorem leafCost_bound (W L a b c g q m queryLength : ℕ)
    (ha : a < W) (hb : b < W) (hc : c < W)
    (hg : g ≤ 100 * (a + b + c + 1)) (hq : q ≤ 100 * (a + b + c + 1))
    (hm : m ≤ 1000 * (L + 1) * (queryLength + 1))
    (hl : queryLength ≤ 2 * (a + b + c) + 7) :
    g + (q + m + 1) ≤ leafBound W L := by
  let P := (L + 1) * (W + 1)
  have hW : W + 1 ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 1 ≤ P := by
    have := Nat.mul_pos (by omega : 0 < L + 1) (by omega : 0 < W + 1)
    omega
  have hs : a + b + c + 1 ≤ 3 * P :=
    (show a + b + c + 1 ≤ 3 * (W + 1) by omega).trans (Nat.mul_le_mul_left 3 hW)
  have hwidth : queryLength + 1 ≤ 8 * (W + 1) := by omega
  have hm' : m ≤ 8000 * P := hm.trans (calc
    1000 * (L + 1) * (queryLength + 1) ≤ 1000 * (L + 1) * (8 * (W + 1)) :=
      Nat.mul_le_mul_left _ hwidth
    _ = 8000 * P := by dsimp [P]; ring)
  have htotal : g + (q + m + 1) ≤ 10000 * P := by omega
  simpa only [leafBound, P, Nat.mul_assoc] using htotal

theorem leaf_eval (rows : List (List ℕ)) (W a b c : ℕ) (d : Data)
    (haW : a < W) (hbW : b < W) (hcW : c < W)
    (ha : d.stacks 3 = CanonicalTupleProgram.unary a)
    (hb : d.stacks 4 = CanonicalTupleProgram.unary b)
    (hc : d.stacks 5 = CanonicalTupleProgram.unary c)
    (hf : d.stacks 15 = SerializationWire.bodyFragment rows) (hr : Ready d) :
    ∃ n ≤ leafBound W (SerializationWire.bodyFragment rows).length, ∃ e : Data,
      Eval leaf n d e ∧ e.stacks = Function.update d.stacks 1 (step rows a b c (d.stacks 1)) := by
  obtain ⟨ng, hng, g, hg, hgs, hgv⟩ := CanonicalTupleGuardProgram.guard_eval a b c d
    ha hb hc hr.1 (hr.2 30 (by decide) (by decide))
    (hr.2 31 (by decide) (by decide)) (hr.2 32 (by decide) (by decide))
  by_cases hv : Valid a b c
  · let q := CanonicalTupleProgram.queryResult a b c g
    have hq := CanonicalTupleProgram.query_eval a b c g
      (by simpa [hgs] using ha) (by simpa [hgs] using hb) (by simpa [hgs] using hc)
      (by simpa [hgs] using hr.1)
      (by simpa [hgs] using hr.2 26 (by decide) (by decide))
      (by simpa [hgs] using hr.2 29 (by decide) (by decide))
    have hqf : q.stacks 15 = ExecClauseRelationScan.encodeFormula (codeFormula rows) := by
      simpa [q, CanonicalTupleProgram.queryResult, hgs, encodeFormula_codeFormula] using hf
    have hqq : q.stacks 26 = ExecClauseRelationScan.encodeClause (codeClause (decoded a b c)) := by
      simp [q, CanonicalTupleProgram.queryResult, encodeClause_codeClause]
    have hqr : CanonicalMembershipProgram.ready q := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        have hlo : 17 ≤ (CanonicalMembershipProgram.scanPort (Fin.castAdd 3 i)).val := by
          simp [CanonicalMembershipProgram.scanPort]
        have hhi : (CanonicalMembershipProgram.scanPort (Fin.castAdd 3 i)).val ≤ 32 := by
          simp [CanonicalMembershipProgram.scanPort]
          omega
        have hne : CanonicalMembershipProgram.scanPort (Fin.castAdd 3 i) ≠ (26 : Fin 40) := by
          intro h
          have he := congrArg Fin.val h
          simp [CanonicalMembershipProgram.scanPort] at he
          omega
        simpa [q, CanonicalTupleProgram.queryResult, hne, hgs] using hr.2 _ hlo hhi
      · simpa [q, CanonicalTupleProgram.queryResult, hgs] using hr.1
      · simpa [q, CanonicalTupleProgram.queryResult, hgs] using hr.2 27 (by decide) (by decide)
      · simpa [q, CanonicalTupleProgram.queryResult, hgs] using hr.2 28 (by decide) (by decide)
    obtain ⟨nm, hnm, e, hm, hms⟩ :=
      CanonicalMembershipProgram.command_eval (codeFormula rows) (codeClause (decoded a b c)) q hqf hqq hqr
    have hrun := hg.seq (Eval.ite_true (test := 14) (no := .base .skip)
      (by simpa [hgv] using hv) (hq.seq hm))
    refine ⟨ng + (CanonicalTupleProgram.queryCost a b c + nm + 1), ?_, e, hrun, ?_⟩
    · rw [encodeFormula_codeFormula, encodeClause_codeClause] at hnm
      exact leafCost_bound W _ a b c ng (CanonicalTupleProgram.queryCost a b c) nm _
        haW hbW hcW hng (CanonicalTupleProgram.queryCost_le a b c) hnm
        (CanonicalTupleProgram.query_length_le a b c)
    · rw [hms]
      funext j
      by_cases hj1 : j = 1
      · subst j
        simp [q, CanonicalTupleProgram.queryResult, hgs, step, hv, membership_output]
      by_cases hj26 : j = 26
      · subst j
        simp [q, CanonicalTupleProgram.queryResult, hgs, hr.2 26 (by decide) (by decide)]
      · simp [q, CanonicalTupleProgram.queryResult, hgs, hj1, hj26]
  · have hflag : g.regs 14 = false := by simp [hgv, hv]
    have hrun := hg.seq (Eval.ite_false
      (yes := .seq CanonicalTupleProgram.query CanonicalMembershipProgram.command)
      hflag (Eval.base (StructuredProgram.Eval.skip g)))
    refine ⟨ng + 1, ?_, g, by simpa only [leaf, Nat.zero_add] using hrun, ?_⟩
    · simpa only [Nat.zero_add, Nat.add_zero] using
        leafCost_bound W (SerializationWire.bodyFragment rows).length a b c ng 0 0 0
          haW hbW hcW hng (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    · simp [hgs, step, hv]

theorem ready_leaf_spec (rows : List (List ℕ)) (n : ℕ) (r : Fin 15 → Bool) :
    CanonicalTripleLoops.LeafSpec leaf (step rows) (2 * n + 1)
      (leafBound (2 * n + 1) (SerializationWire.bodyFragment rows).length)
      ⟨r, CanonicalDriverSetup.readyStacks n (SerializationWire.bodyFragment rows)⟩ := by
  intro a b c d haW hbW hcW hframe ha hb hc
  have hfixed (j : Fin 40) (hlo : 17 ≤ j.val) (hhi : j.val ≤ 32) : d.stacks j = [] := by
    have he := hframe j (by intro h; have := congrArg Fin.val h; simp [CanonicalTripleLoops.coordinate] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [CanonicalTripleLoops.coordinate] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [CanonicalTripleLoops.coordinate] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [CanonicalTripleLoops.remaining] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [CanonicalTripleLoops.remaining] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [CanonicalTripleLoops.remaining] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
    rw [he]
    simp [CanonicalDriverSetup.readyStacks]
    split_ifs <;> simp_all only [Fin.ext_iff] <;> omega
  have h2 : d.stacks 2 = [] := by
    have h := hframe 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [CanonicalDriverSetup.readyStacks] using h
  have hf : d.stacks 15 = SerializationWire.bodyFragment rows := by
    have h := hframe 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [CanonicalDriverSetup.readyStacks] using h
  obtain ⟨t, ht, e, he, hes⟩ := leaf_eval rows (2 * n + 1) a b c d haW hbW hcW
    (by simpa [CanonicalTripleLoops.coordinate] using ha)
    (by simpa [CanonicalTripleLoops.coordinate] using hb)
    (by simpa [CanonicalTripleLoops.coordinate] using hc) hf ⟨h2, hfixed⟩
  exact ⟨t, e, ht, he, hes⟩

end Sudoku.CanonicalLeafProgram
