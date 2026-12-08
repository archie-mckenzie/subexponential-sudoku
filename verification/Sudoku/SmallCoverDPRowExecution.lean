import Sudoku.SmallCoverDPRowProgram
import Sudoku.SmallCoverDPCellProgram

/-!
# Execution and bit runtime of one weighted-cover table row

The callback is the concrete cell program. The execution theorem has no
assumed callback, arithmetic, lookup or serialization oracle. Its input is
a materialized table, an edge, its binary weight, and a list of valid masks.
-/

namespace Sudoku.SmallCoverDPRowExecution

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SmallCoverDPRowProgram (Data Code ports loaded Quiet moveMask emitPair)
open SmallCoverDPCellProgram (differenceWord result)

def callback : Code := .seq moveMask SmallCoverDPCellProgram.command
def command : Code := RecordPrograms.iterate ports callback
def program := compiled command (9 : Fin 25) 16

def Prepared (table : List (List Bool × List Bool)) (edge weight : List Bool)
    (d : Data) : Prop :=
  Quiet d ∧ d.stacks 12 = edge ∧
    d.stacks 14 = Subexp.SelectorProgram.rawRecords table ∧ d.stacks 15 = weight

def ValidMask (table : List (List Bool × List Bool)) (edge mask : List Bool) : Prop :=
  mask.length = edge.length ∧ ∃ x y,
    table.lookup mask = some x ∧ table.lookup (differenceWord mask edge) = some y

def stepCost (table : List (List Bool × List Bool)) (edge weight mask : List Bool) : ℕ :=
  3 * mask.length + 3 + SmallCoverDPCellProgram.cellBudget table mask edge weight
    ((table.lookup mask).getD []) ((table.lookup (differenceWord mask edge)).getD [])

def Effect (table : List (List Bool × List Bool)) (edge weight mask : List Bool)
    (a b : Data) : Prop :=
  b.stacks 16 = emitPair (result table edge weight) mask ++ a.stacks 16

/-- Every iteration invokes the concrete mask-difference, lookup, arithmetic
and record-writing code. Validity only states that the queried table keys exist. -/
theorem callback_eval (table : List (List Bool × List Bool)) (edge weight mask tail : List Bool)
    (base : Data) (hbase : Prepared table edge weight base)
    (hmask : ValidMask table edge mask) :
    ∃ (n : ℕ) (next : Data), n ≤ stepCost table edge weight mask ∧
      Prepared table edge weight next ∧ Effect table edge weight mask base next ∧
      Eval callback n (RecordPrograms.state ports base false true false tail mask.reverse)
        (RecordPrograms.state ports next false true false tail []) := by
  obtain ⟨hq, hedge, htable, hweight⟩ := hbase
  obtain ⟨hwidth, x, y, hx, hy⟩ := hmask
  let d := RecordPrograms.state ports (loaded base mask) false true false tail []
  have hmove := SmallCoverDPRowProgram.moveMask_eval base mask tail hq.mask_empty
  have hready : SmallCoverDPCellProgram.Ready d := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨h9, h10, h12, h14, h15, h16⟩ := hi
    have hb := hq i (by simp [h9, h12, h14, h15, h16])
    by_cases h11 : i = 11
    · subst i; simp [d, RecordPrograms.state, SmallCoverDPRowProgram.ports]
    · simpa [d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
        SmallCoverDPRowProgram.loaded, h9, h10, h11] using hb
  obtain ⟨n, hn, e, he, hs, hr⟩ := SmallCoverDPCellProgram.cell_eval d table
    mask edge weight x y hready
    (by simp [d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
      SmallCoverDPRowProgram.loaded])
    (by simpa [d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
      SmallCoverDPRowProgram.loaded] using hedge)
    (by simpa [d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
      SmallCoverDPRowProgram.loaded] using htable)
    (by simpa [d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
      SmallCoverDPRowProgram.loaded] using hweight) hwidth hx hy
  have hprepared : Prepared table edge weight e := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have hb := hq i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      obtain ⟨h9, h12, h14, h15, h16⟩ := hi
      by_cases h10 : i = 10
      · subst i; simp [hs]
      by_cases h11 : i = 11
      · subst i; simp [hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports]
      simpa [hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
        SmallCoverDPRowProgram.loaded, h9, h10, h11, h16] using hb
    · simpa [hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
        SmallCoverDPRowProgram.loaded] using hedge
    · simpa [hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
        SmallCoverDPRowProgram.loaded] using htable
    · simpa [hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
        SmallCoverDPRowProgram.loaded] using hweight
  have hself : RecordPrograms.state ports e false true false tail [] = e := by
    apply RecordPrograms.state_eq_self
    · simpa [d, RecordPrograms.state, SmallCoverDPRowProgram.ports] using hr 13 (by decide)
    · simpa [d, RecordPrograms.state, SmallCoverDPRowProgram.ports] using hr 14 (by decide)
    · simpa [d, RecordPrograms.state, SmallCoverDPRowProgram.ports] using hr 15 (by decide)
    · simp [hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports]
    · simp [hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports]
  refine ⟨3 * mask.length + 3 + n, e, ?_, hprepared, ?_, ?_⟩
  · simpa [stepCost, hx, hy] using Nat.add_le_add_left hn (3 * mask.length + 3)
  · simp [Effect, hs, d, RecordPrograms.state, SmallCoverDPRowProgram.ports,
      SmallCoverDPRowProgram.loaded, emitPair,
      SmallCoverDPCellProgram.result_of_lookup table edge weight mask x y hx hy,
      List.append_assoc]
  · rw [hself]
    exact hmove.seq he

/-- A complete row scans the supplied masks with one fixed while loop.
The previous table survives and the new table contains the computed keyed values. -/
theorem command_eval (table : List (List Bool × List Bool)) (edge weight : List Bool)
    (masks : List (List Bool)) (base : Data)
    (hbase : Prepared table edge weight base)
    (hvalid : ∀ mask ∈ masks, ValidMask table edge mask) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 3 + RecordPrograms.budget (stepCost table edge weight) masks ∧
      Prepared table edge weight next ∧
      next.stacks 16 = Subexp.SelectorProgram.rawRecords
        (masks.reverse.map (fun mask => (mask, result table edge weight mask))) ++ base.stacks 16 ∧
      Eval command n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id masks) [])
        (RecordPrograms.state ports next false true false [] []) := by
  have hc : DPRecordMapLoop.OnRecords ports callback (stepCost table edge weight)
      (Prepared table edge weight) (Effect table edge weight) masks := by
    intro mask hm tail d hd
    exact callback_eval table edge weight mask tail d hd (hvalid mask hm)
  obtain ⟨n, next, hn, hp, hv, he⟩ := DPRecordMapLoop.iterate_run ports callback
    (stepCost table edge weight) (Prepared table edge weight) (Effect table edge weight)
    masks hc [] base hbase v pr f
  have hout := DPRecordMapLoop.visits_output (Effect table edge weight)
    (emitPair (result table edge weight)) (16 : Fin 25) (fun _ _ _ h => h) hv
  rw [SmallCoverDPRowProgram.prependFold_pairs] at hout
  exact ⟨n, next, hn, hp, hout, by simpa [command] using he⟩

/-- Concrete primitive execution of the complete prepared row. The compiler
overhead is constant and independent of all mask, table and weight lengths. -/
theorem primitive_row (table : List (List Bool × List Bool)) (edge weight : List Bool)
    (masks : List (List Bool)) (base : Data)
    (hbase : Prepared table edge weight base)
    (hvalid : ∀ mask ∈ masks, ValidMask table edge mask) (v pr f : Bool) :
    ∃ next : Data, Prepared table edge weight next ∧
      next.stacks 16 = Subexp.SelectorProgram.rawRecords
        (masks.reverse.map (fun mask => (mask, result table edge weight mask))) ++ base.stacks 16 ∧
      Computation.RunsIn (SqrtLogSpace.GuardedCompiler.primitive program).step
        (7 * (4 + RecordPrograms.budget (stepCost table edge weight) masks))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program
          ((RecordPrograms.state ports base v pr f
            (Encoding.encodeList id masks) []).withPC (some program.entry)))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program
          ((RecordPrograms.state ports next false true false [] []).withPC none)) := by
  obtain ⟨n, next, hn, hp, ho, he⟩ := command_eval table edge weight masks base hbase hvalid v pr f
  refine ⟨next, hp, ho, SqrtLogSpace.GuardedCompiler.primitive_execution program ?_⟩
  refine ⟨n + 1, by omega, ?_⟩
  simpa [program] using compiled_halt_trace he (9 : Fin 25) 16

theorem lookup_width (table : List (List Bool × List Bool)) (K W : ℕ)
    (hwidth : ∀ p ∈ table, p.1.length ≤ K ∧ p.2.length ≤ W)
    (key bits : List Bool) (hlookup : table.lookup key = some bits) : bits.length ≤ W := by
  obtain ⟨left, right, rfl, _⟩ := List.lookup_eq_some_iff.mp hlookup
  exact (hwidth (key, bits) (by simp)).2

/-- A polynomial bound in the number of materialized states and bit widths.
The potentially exponential numeric magnitude of weights never appears. -/
theorem stepCost_le (table : List (List Bool × List Bool)) (edge weight mask : List Bool)
    (K W : ℕ) (hwidth : ∀ p ∈ table, p.1.length ≤ K ∧ p.2.length ≤ W)
    (hm : mask.length ≤ K) (hvalid : ValidMask table edge mask) :
    stepCost table edge weight mask ≤
      2000 * (table.length + 1) * (K + W + weight.length + 1) := by
  obtain ⟨heq, x, y, hx, hy⟩ := hvalid
  have hxw := lookup_width table K W hwidth mask x hx
  have hyw := lookup_width table K W hwidth (differenceWord mask edge) y hy
  have hd : (differenceWord mask edge).length = mask.length := by
    simp [differenceWord, List.length_zipWith, heq]
  have ht := AssociativeScanBound.rawRecords_length_le K W table hwidth
  have hs := AssociativeScanBound.scanBudget_le K W mask table hwidth
  have hs' := AssociativeScanBound.scanBudget_le K W (differenceWord mask edge) table hwidth
  rw [hd] at hs'
  simp only [stepCost, SmallCoverDPCellProgram.cellBudget, hx, hy, Option.getD_some]
  have hmul := Nat.mul_le_mul_left table.length hm
  nlinarith

theorem rowBudget_le (table : List (List Bool × List Bool)) (edge weight : List Bool)
    (masks : List (List Bool)) (K W : ℕ)
    (hwidth : ∀ p ∈ table, p.1.length ≤ K ∧ p.2.length ≤ W)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hvalid : ∀ mask ∈ masks, ValidMask table edge mask) :
    4 + RecordPrograms.budget (stepCost table edge weight) masks ≤
      4 + masks.length *
        (6 * K + 2000 * (table.length + 1) * (K + W + weight.length + 1) + 7) := by
  exact Nat.add_le_add_left (DPRecordMapLoop.budget_le _ masks K _ hm
    (fun mask h => stepCost_le table edge weight mask K W hwidth (hm mask h) (hvalid mask h))) 4

/-- The physical writer prepends entries, so its exact output ordering is
the reverse of the mask input. Every queried key remains present. -/
def updatedTable (masks : List (List Bool)) (table : List (List Bool × List Bool))
    (edge weight : List Bool) : List (List Bool × List Bool) :=
  masks.reverse.map (fun mask => (mask, result table edge weight mask))

private theorem lookup_graph (keys : List (List Bool)) (payload : List Bool → List Bool)
    (key : List Bool) (hkey : key ∈ keys) :
    (keys.map (fun k => (k, payload k))).lookup key = some (payload key) := by
  induction keys with
  | nil => simp at hkey
  | cons first rest ih =>
      by_cases h : key = first
      · subst first; simp
      · have ht : key ∈ rest := (List.mem_cons.mp hkey).resolve_left h
        simpa [List.lookup_cons, beq_false_of_ne h] using ih ht

theorem updatedTable_lookup (masks : List (List Bool))
    (table : List (List Bool × List Bool)) (edge weight mask : List Bool)
    (hmask : mask ∈ masks) :
    (updatedTable masks table edge weight).lookup mask =
      some (result table edge weight mask) := by
  exact lookup_graph masks.reverse (result table edge weight) mask (by simpa using hmask)

theorem updatedTable_length (masks : List (List Bool))
    (table : List (List Bool × List Bool)) (edge weight : List Bool) :
    (updatedTable masks table edge weight).length = masks.length := by
  simp [updatedTable]

theorem lookupDefault_length_le (table : List (List Bool × List Bool)) (W : ℕ)
    (hwidth : ∀ p ∈ table, p.2.length ≤ W) (key : List Bool) :
    ((table.lookup key).getD []).length ≤ W := by
  cases h : table.lookup key with
  | none => simp
  | some bits =>
      obtain ⟨left, right, htable, _⟩ := List.lookup_eq_some_iff.mp h
      have hm : (key, bits) ∈ table := by rw [htable]; simp
      exact hwidth (key, bits) hm

/-- Numeric comparison tolerates high zero padding. Tracking word lengths
separately shows that one row increases the maximum width by at most one. -/
theorem result_length_le (table : List (List Bool × List Bool)) (W : ℕ)
    (hwidth : ∀ p ∈ table, p.2.length ≤ W) (edge weight mask : List Bool) :
    (result table edge weight mask).length ≤ max W weight.length + 1 := by
  have hx := lookupDefault_length_le table W hwidth mask
  have hy := lookupDefault_length_le table W hwidth (differenceWord mask edge)
  have ha := BinaryArithmetic.length_addCarry false weight
    ((table.lookup (differenceWord mask edge)).getD [])
  have hm := MinPlusCellProgram.length_minBits ((table.lookup mask).getD [])
    (BinaryArithmetic.add weight ((table.lookup (differenceWord mask edge)).getD []))
  change (BinaryArithmetic.add weight _).length ≤ _ at ha
  change (result table edge weight mask).length ≤ _ at hm
  apply hm.trans
  apply max_le
  · exact hx.trans ((le_max_left W weight.length).trans (Nat.le_add_right _ 1))
  · exact ha.trans (Nat.add_le_add_right
      (max_le (le_max_right W weight.length)
        (hy.trans (le_max_left W weight.length))) 1)

theorem updatedTable_width (masks : List (List Bool))
    (table : List (List Bool × List Bool)) (edge weight : List Bool) (K W : ℕ)
    (hwidth : ∀ p ∈ table, p.2.length ≤ W)
    (hmask : ∀ mask ∈ masks, mask.length ≤ K) :
    ∀ p ∈ updatedTable masks table edge weight,
      p.1.length ≤ K ∧ p.2.length ≤ max W weight.length + 1 := by
  intro p hp
  obtain ⟨mask, hm, rfl⟩ := List.mem_map.mp hp
  have hmem : mask ∈ masks := by simpa using hm
  exact ⟨hmask mask hmem, result_length_le table W hwidth edge weight mask⟩

end Sudoku.SmallCoverDPRowExecution
