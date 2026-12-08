import Sudoku.SmallCoverDPFamilyProgram

/-!
# One measured iteration of the weighted-cover family loop

This composes the concrete frame reader, membership-and-containment test,
whole table-row program, table replacement and cleanup. The conclusion
describes the physical change to the three mutable stores. There is no
callback execution hypothesis in the theorem.
-/

namespace Sudoku.SmallCoverDPFamilyStep

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SmallCoverDPFamilyStorage
open SmallCoverDPFamilyProgram

/-- Between candidate records only the current table and persistent query
context may occupy stacks. The current family suffix and selection suffix
are the two streams consumed by the loop. -/
def Ready (d : Data) : Prop :=
  ∀ i : Fin 35, i ∉ ([14,25,26,27,31,32,33,34] : List (Fin 35)) → d.stacks i = []

def nextTable (masks : List (List Bool)) (target : List Bool)
    (table : List (List Bool × List Bool)) (edge weight : List Bool) (selected : Bool) :=
  if eligible target edge selected then updatedTable masks table edge weight else table

def bodyBudget (masks : List (List Bool)) (target : List Bool)
    (table : List (List Bool × List Bool)) (edge weight : List Bool) : ℕ :=
  (9 * edge.length + 9 * weight.length + 16) +
    (64 * (edge.length + target.length + 1) +
      ((updateBudget masks table edge weight + 1) +
        ((2 * edge.length + 2 * weight.length + 6) + 1)))

def peeked (d : Data) : Data :=
  ⟨readRegs d.regs 19 16 (d.stacks 34).head?, d.stacks⟩

theorem peek_eval (d : Data) : Eval peek 1 d (peeked d) := by
  exact Eval.base (StructuredProgram.Eval.atom (.peek 34 19 16) d)

@[simp] theorem peeked_flag (d : Data) :
    (peeked d).regs 16 = (d.stacks 34).head?.isSome := by
  simp [peeked, readRegs]

/-- One fixed loop body, including the case where the membership/containment
test skips a candidate. The selected branch executes the actual row program. -/
theorem body_eval (d : Data) (masks : List (List Bool))
    (target : List Bool) (table : List (List Bool × List Bool))
    (edge weight tail : List Bool) (selected : Bool) (selection : List Bool)
    (hready : Ready d)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h25 : d.stacks 25 = Encoding.encodeList id masks)
    (h26 : d.stacks 26 = target)
    (h31 : d.stacks 31 = selected :: selection)
    (h34 : d.stacks 34 = Encoding.frame edge ++ Encoding.frame weight ++ tail)
    (hwidth : edge.length = target.length)
    (hvalid : ∀ mask ∈ masks, SmallCoverDPRowExecution.ValidMask table edge mask) :
    ∃ n ≤ bodyBudget masks target table edge weight, ∃ e : Data,
      Eval body n d e ∧ Ready e ∧
      e.stacks = Function.update (Function.update (Function.update d.stacks 14
        (Subexp.SelectorProgram.rawRecords (nextTable masks target table edge weight selected)))
          31 selection) 34 tail ∧ e.regs 16 = tail.head?.isSome := by
  have h9 := hready 9 (by decide)
  have h12 := hready 12 (by decide)
  have h13 := hready 13 (by decide)
  have h15 := hready 15 (by decide)
  have h16 := hready 16 (by decide)
  have h17 := hready 17 (by decide)
  have h24 := hready 24 (by decide)
  have h29 := hready 29 (by decide)
  have h30 := hready 30 (by decide)
  obtain ⟨a, ha, has, har⟩ := SmallCoverDPFamilyStorage.readPair_eval d edge weight tail
    h34 h12 h15 h29
  obtain ⟨nf, hnf, b, hb, hbs, hflag, hloop⟩ := SmallCoverDPEdgeFilter.command_eval
    a selected selection
    (by simpa [has] using h13) (by simpa [has] using h17)
    (by simpa [has] using h24) (by simpa [has] using h30)
    (by simpa [has] using h31) (by simpa [has, h26] using hwidth)
  have hb14 : b.stacks 14 = Subexp.SelectorProgram.rawRecords table := by
    simpa [hbs, has] using h14
  have hb12 : b.stacks 12 = edge := by simp [hbs, has]
  have hb15 : b.stacks 15 = weight := by simp [hbs, has]
  have hb25 : b.stacks 25 = Encoding.encodeList id masks := by
    simpa [hbs, has] using h25
  have hb9 : b.stacks 9 = [] := by simpa [hbs, has] using h9
  have hb16 : b.stacks 16 = [] := by simpa [hbs, has] using h16
  have hb30 : b.stacks 30 = [] := by simpa [hbs, has] using h30
  have hflag' : b.regs 17 = eligible target edge selected := by
    simpa [SmallCoverDPEdgeFilter.accepts, eligible, has, h26] using hflag
  have hbq : RowReady b := by
    intro i hi
    have hnot : rowPorts i ∉ ([14,25,26,27,31,32,33,34] : List (Fin 35)) := by
      fin_cases i <;> simp_all [rowPorts]
    have hh := hready (rowPorts i) hnot
    fin_cases i <;>
      simp_all [RowReady, localState, rowPorts, hbs, has]
  have hbranch : ∃ k ≤ updateBudget masks table edge weight + 1, ∃ c : Data,
      Eval (.ite 17 updateTable (.base .skip)) k b c ∧
      c.stacks = Function.update b.stacks 14
        (Subexp.SelectorProgram.rawRecords (nextTable masks target table edge weight selected)) := by
    cases he : eligible target edge selected with
    | false =>
      refine ⟨1, by omega, b,
        Eval.ite_false (yes := updateTable) (by simpa [he] using hflag')
          (Eval.base (StructuredProgram.Eval.skip b)), ?_⟩
      simp only [nextTable, he, Bool.false_eq_true, ite_false]
      funext i
      by_cases hi : i = 14
      · subst i; simp [hb14]
      · simp [hi]
    | true =>
      obtain ⟨k, hk, c, hc, hcs, hcr⟩ := updateTable_eval b table edge weight masks
        hbq hb9 hb12 hb14 hb15 hb16 hb25 hb30 hvalid
      refine ⟨k + 1, by omega, c,
        Eval.ite_true (no := (.base .skip : Code)) (by simpa [he] using hflag') hc, ?_⟩
      simpa only [nextTable, he, ite_true] using hcs
  obtain ⟨k, hk, c, hc, hcs⟩ := hbranch
  have hclean := SmallCoverDPFamilyStorage.cleanupPair_eval c
  have hpeek := peek_eval (pairCleared c)
  let e := peeked (pairCleared c)
  have hs : e.stacks = Function.update (Function.update (Function.update d.stacks 14
      (Subexp.SelectorProgram.rawRecords (nextTable masks target table edge weight selected)))
        31 selection) 34 tail := by
    rw [show e.stacks = (pairCleared c).stacks from rfl]
    simp only [pairCleared, hcs, hbs, has]
    funext i
    by_cases hi12 : i = 12
    · subst i; simp [h12]
    by_cases hi15 : i = 15
    · subst i; simp [h15]
    by_cases hi14 : i = 14
    · subst i; simp
    by_cases hi31 : i = 31
    · subst i; simp
    by_cases hi34 : i = 34
    · subst i; simp
    simp [hi12, hi15, hi14, hi31, hi34]
  have heReady : Ready e := by
    intro i hi
    have h14i : i ≠ 14 := by intro h; subst i; simp at hi
    have h31i : i ≠ 31 := by intro h; subst i; simp at hi
    have h34i : i ≠ 34 := by intro h; subst i; simp at hi
    simpa [hs, h14i, h31i, h34i] using hready i hi
  have heflag : e.regs 16 = tail.head?.isSome := by
    change (peeked (pairCleared c)).regs 16 = _
    rw [peeked_flag]
    simp [pairCleared, hcs, hbs, has]
  have hrun := ha.seq (hb.seq (hc.seq (hclean.seq hpeek)))
  refine ⟨(9 * edge.length + 9 * weight.length + 16) +
    (nf + (k + ((2 * (c.stacks 12).length + 2 * (c.stacks 15).length + 6) + 1))),
    ?_, e, hrun, heReady, hs, heflag⟩
  have hc12 : c.stacks 12 = edge := by simp [hcs, hb12]
  have hc15 : c.stacks 15 = weight := by simp [hcs, hb15]
  have hnf' : nf ≤ 64 * (edge.length + target.length + 1) := by
    simpa [has, h26] using hnf
  rw [hc12, hc15]
  unfold bodyBudget
  omega

/-- A uniform polynomial bound for one candidate step. The next row may
contain one additional padding bit; that growth is included here. -/
theorem bodyBudget_le (masks : List (List Bool)) (target : List Bool)
    (table : List (List Bool × List Bool)) (edge weight : List Bool) (B K W : ℕ)
    (hmcount : masks.length ≤ B) (htcount : table.length ≤ B)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (ht : ∀ p ∈ table, p.1.length ≤ K ∧ p.2.length ≤ W)
    (he : edge.length ≤ K) (hY : target.length ≤ K) (hw : weight.length ≤ W)
    (hvalid : ∀ mask ∈ masks, SmallCoverDPRowExecution.ValidMask table edge mask) :
    bodyBudget masks target table edge weight ≤
      100000 * (B + 1) ^ 2 * (K + W + 2) := by
  have hG := Encoding.length_encodeList_upper (id : List Bool → List Bool) masks K hm
  have hG' : (Encoding.encodeList id masks).length ≤ 1 + (2 * K + 2) * B := by
    exact hG.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmcount) _)
  have hT := AssociativeScanBound.rawRecords_length_le K W table ht
  have hT' : (Subexp.SelectorProgram.rawRecords table).length ≤
      B * (2 * K + 2 * W + 2) :=
    hT.trans (Nat.mul_le_mul_right _ htcount)
  have hnew : ∀ p ∈ updatedTable masks table edge weight,
      p.1.length ≤ K ∧ p.2.length ≤ W + 1 := by
    have h := SmallCoverDPRowExecution.updatedTable_width masks table edge weight K W
      (fun p hp => (ht p hp).2) hm
    simpa only [SmallCoverDPFamilyProgram.updatedTable,
      SmallCoverDPRowExecution.updatedTable, Nat.max_eq_left hw] using h
  have hN := AssociativeScanBound.rawRecords_length_le K (W + 1)
    (updatedTable masks table edge weight) hnew
  have hN' : (Subexp.SelectorProgram.rawRecords (updatedTable masks table edge weight)).length ≤
      B * (2 * K + 2 * (W + 1) + 2) := by
    apply hN.trans
    apply Nat.mul_le_mul_right
    simpa [updatedTable] using hmcount
  have hR := SmallCoverDPRowExecution.rowBudget_le table edge weight masks K W ht hm hvalid
  have hR' : 4 + RecordPrograms.budget
      (SmallCoverDPRowExecution.stepCost table edge weight) masks ≤
      4 + B * (6 * K + 2000 * (B + 1) * (K + W + W + 1) + 7) := by
    apply hR.trans
    gcongr
  unfold bodyBudget updateBudget
  nlinarith [Nat.zero_le (B * B * K), Nat.zero_le (B * B * W),
    Nat.zero_le (B * B), Nat.zero_le (B * K), Nat.zero_le (B * W)]

end Sudoku.SmallCoverDPFamilyStep
