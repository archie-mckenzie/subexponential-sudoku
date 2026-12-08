import Sudoku.GreedyFingerprintCallbackProgram
import Sudoku.GreedyFingerprintStorage
import Sudoku.GreedyBoundedRecordLoop

/-!
The concrete all-fingerprint pass. Its parser callback is instantiated by
actual initialization, greedy rounds, Boolean union, serialization and erasure.
A single source/output capacity is preserved while records are consumed and
at most one equal-width container record is emitted for each fingerprint.
-/

namespace Sudoku.GreedyAllFingerprintsCorrectness

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyAllFingerprintsProgram

abbrev Data := GreedyRoundProgram.Data
abbrev Code := GreedyRoundProgram.Code
abbrev ports := Native.ports.records

/-- Specification-level interpretation of a reversed dense record. The
executing machine reads its bits through the concrete mask programs. -/
def decode {m : ℕ} (bits : List Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ((bits.reverse.drop i.val).head?).getD false = true)

@[simp] theorem decode_row {m : ℕ} (row : Finset (Fin m)) :
    decode (GreedyColumnSemantics.incidenceRow row) = row := by
  ext i
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [GreedyColumnSemantics.read_incidenceRow]
  simp only [decide_eq_true_eq]

def keep {m : ℕ} (ell : ℕ) (bits : List Bool) : Bool := decide ((decode (m := m) bits).card < ell)

def containerWord {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (bits : List Bool) : List Bool :=
  GreedyColumnSemantics.incidenceRow
    (GreedyContainers.container ground rows.toFinset ell d (decode bits))

def ValidRow {m : ℕ} (rows : List (Finset (Fin m))) (bits : List Bool) : Prop :=
  ∃ target ∈ rows, bits = GreedyColumnSemantics.incidenceRow target

/-- Only the unread input and growing output are excluded from the core
bound. All parameter words, the full family, and retained scratch are charged. -/
structure Ready {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d D : ℕ) (a : Data) : Prop where
  family : a.stacks GreedyRoundProgram.Port.family = GreedyRoundProgram.familyWire rows
  ground : a.stacks GreedyRoundProgram.Port.ground = GreedyActiveProgram.mask ground
  threshold : a.stacks GreedyRoundProgram.Port.threshold = Subexp.UnaryCompare.encode (ell*d)
  width : a.stacks Native.Port.width = List.replicate m false
  ell : (a.stacks Native.Port.ell).length = ell
  temporary : a.stacks GreedyRoundProgram.Port.copyScratch = []
  empty : ∀ j ∈ Native.completedScratch, a.stacks j = []
  core : GreedyFingerprintStorage.coreBits a ≤ D

def callbackBudget (m r D C ell d : ℕ) : ℕ :=
  GreedyFingerprintCallbackProgram.budget m r (D+C+m) (ell*d) ell

/-- All masks in this loop are runtime words. The only family assumptions
are the distinctness and cardinality facts proved by canonical enumeration. -/
theorem callback_contract {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d D C : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) :
    GreedyBoundedRecordLoop.Contract ports GreedyFingerprintCallbackProgram.command
      (fun _ => false) (fun _ => callbackBudget m rows.length D C ell d)
      (Ready ground rows ell d D)
      (outputEffect Native.Port.output (keep (m := m) ell) (containerWord ground rows ell d))
      (ValidRow rows) Native.Port.output C := by
  intro bits tail base hrow hbase hcapacity
  obtain ⟨target, htarget, rfl⟩ := hrow
  let a := RecordPrograms.state ports base false true false tail
    (GreedyColumnSemantics.incidenceRow target).reverse
  have htargetWord : a.stacks GreedyRoundProgram.Port.target = GreedyActiveProgram.mask target := by
    change (RecordPrograms.state ports base false true false tail
      (GreedyColumnSemantics.incidenceRow target).reverse).stacks ports.payload = _
    rw [RecordPrograms.state_payload]
    simp only [GreedyColumnSemantics.incidenceRow, List.reverse_reverse, GreedyActiveProgram.mask]
  have hframe (j : Fin 64) (hs : j ≠ Native.Port.source)
      (ht : j ≠ GreedyRoundProgram.Port.target) : a.stacks j = base.stacks j :=
    RecordPrograms.state_stack_frame ports base false true false tail _ j hs ht
  have hclean : GreedyFingerprintCallbackProgram.CleanInput a := by
    intro j hj hjt
    have hjs : j ≠ Native.Port.source := by
      intro h
      subst j
      exact (by decide : Native.Port.source ∉ Native.completedScratch) hj
    exact (hframe j hjs hjt).trans (hbase.empty j hj)
  have hbits : stackBits a.stacks ≤ D+C+m := by
    apply GreedyFingerprintStorage.callback_live_le base _ tail D C m
      (hbase.empty _ (by decide)) hbase.core
    · omega
    · simp only [GreedyColumnSemantics.incidenceRow_length, le_refl]
  obtain ⟨n, b, hn', he, hb⟩ := GreedyFingerprintCallbackProgram.callback_eval
    ground target rows hn ell d hsmall (D+C+m) a
    ((hframe _ (by decide) (by decide)).trans hbase.family)
    ((hframe _ (by decide) (by decide)).trans hbase.ground) htargetWord
    ((hframe _ (by decide) (by decide)).trans hbase.threshold)
    ((hframe _ (by decide) (by decide)).trans hbase.width)
    ((hframe _ (by decide) (by decide)).trans hbase.temporary)
    (by rw [hframe _ (by decide) (by decide)]; exact hbase.ell)
    hclean hbits
  have hbaseFrame (j : Fin 64) (hj : j ∉ Native.completedScratch)
      (hjo : j ≠ Native.Port.output) (hjs : j ≠ Native.Port.source) :
      b.stacks j = base.stacks j := by
    have hjt : j ≠ GreedyRoundProgram.Port.target := by
      intro h
      subst j
      exact hj (by decide)
    exact (hb.frame j hj hjo).trans (hframe j hjs hjt)
  have hbReady : Ready ground rows ell d D b := by
    refine ⟨(hbaseFrame _ (by decide) (by decide) (by decide)).trans hbase.family,
      (hbaseFrame _ (by decide) (by decide) (by decide)).trans hbase.ground,
      (hbaseFrame _ (by decide) (by decide) (by decide)).trans hbase.threshold,
      (hbaseFrame _ (by decide) (by decide) (by decide)).trans hbase.width,
      ?_, (hbaseFrame _ (by decide) (by decide) (by decide)).trans hbase.temporary,
      hb.empty, ?_⟩
    · rw [hbaseFrame _ (by decide) (by decide) (by decide)]
      exact hbase.ell
    · rw [GreedyFingerprintStorage.coreBits_eq_of_cleanup base b hbase.empty hb.empty hbaseFrame]
      exact hbase.core
  have houtput : b.stacks Native.Port.output = emitWord (keep (m := m) ell)
      (containerWord ground rows ell d) (GreedyColumnSemantics.incidenceRow target)
      (base.stacks Native.Port.output) := by
    have ho := hframe Native.Port.output (by decide) (by decide)
    simp only [emitWord, keep, containerWord, decode_row, decide_eq_true_eq]
    change b.stacks Native.Port.output =
      if target.card < ell then true :: (Encoding.frame
        (GreedyActiveProgram.mask (GreedyContainers.container ground rows.toFinset ell d target)).reverse ++
          base.stacks Native.Port.output) else base.stacks Native.Port.output
    simpa only [ho] using hb.output
  have hsource : b.stacks ports.source = tail := by
    rw [hb.frame _ (by decide) (by decide)]
    exact RecordPrograms.state_source ports base false true false tail _
  have hstate : RecordPrograms.state ports b false true false tail [] = b :=
    RecordPrograms.state_eq_self ports b false true false tail [] hb.tag hb.present hb.found
      hsource (hb.empty _ (by decide))
  refine ⟨n, b, hn', hbReady, houtput, ?_, ?_⟩
  · rw [houtput]
    unfold emitWord
    split
    · simp only [List.length_cons, List.length_append, Encoding.length_frame,
        containerWord, GreedyColumnSemantics.incidenceRow_length,
        GreedyBoundedRecordLoop.allowance, GreedyColumnSemantics.incidenceRow_length]
      omega
    · exact Nat.le_add_right _ _
  · rw [hstate]
    exact he

/-- Modifying only the two stream ports preserves every fixed master and
all physically cleared callback workspace. -/
theorem Ready.stream_frame {m : ℕ} {ground : Finset (Fin m)}
    {rows : List (Finset (Fin m))} {ell d D : ℕ} {a b : Data}
    (ha : Ready ground rows ell d D a)
    (hf : ∀ j, j ≠ Native.Port.source → j ≠ Native.Port.output → b.stacks j = a.stacks j) :
    Ready ground rows ell d D b := by
  have hcore : GreedyFingerprintStorage.coreBits b = GreedyFingerprintStorage.coreBits a := by
    apply congrArg stackBits
    funext j
    by_cases hs : j = Native.Port.source
    · subst j; simp [GreedyFingerprintStorage.coreStacks, Native.Port.source, Native.Port.output]
    by_cases ho : j = Native.Port.output
    · subst j; simp [GreedyFingerprintStorage.coreStacks, Native.Port.source, Native.Port.output]
    simp only [GreedyFingerprintStorage.coreStacks, Function.update_of_ne hs,
      Function.update_of_ne ho, hf j hs ho]
  refine ⟨(hf _ (by decide) (by decide)).trans ha.family,
    (hf _ (by decide) (by decide)).trans ha.ground,
    (hf _ (by decide) (by decide)).trans ha.threshold,
    (hf _ (by decide) (by decide)).trans ha.width, ?_,
    (hf _ (by decide) (by decide)).trans ha.temporary, ?_, ?_⟩
  · rw [hf _ (by decide) (by decide)]; exact ha.ell
  · intro j hj
    have hs : j ≠ Native.Port.source := by
      intro h; subst j; exact (by decide : Native.Port.source ∉ Native.completedScratch) hj
    have ho : j ≠ Native.Port.output := by
      intro h; subst j; exact (by decide : Native.Port.output ∉ Native.completedScratch) hj
    exact (hf j hs ho).trans (ha.empty j hj)
  · rw [hcore]; exact ha.core

theorem Ready.record_state {m : ℕ} {ground : Finset (Fin m)}
    {rows : List (Finset (Fin m))} {ell d D : ℕ} {a : Data}
    (ha : Ready ground rows ell d D a) (tag present found : Bool) (tail : List Bool) :
    Ready ground rows ell d D (RecordPrograms.state ports a tag present found tail []) := by
  apply ha.stream_frame
  intro j hjs hjo
  by_cases hjt : j = GreedyRoundProgram.Port.target
  · subst j
    exact (RecordPrograms.state_payload ports a tag present found tail []).trans
      (ha.empty _ (by decide)).symm
  · exact RecordPrograms.state_stack_frame ports a tag present found tail [] j hjs hjt

/-- The emitted list is serialized in reverse processing order. This is an
actual stack order, so no uncharged final reversal of the record list occurs. -/
theorem emitted_rows {m : ℕ} (ground : Finset (Fin m))
    (family : List (Finset (Fin m))) (ell d : ℕ)
    (rows : List (Finset (Fin m))) (acc : List (List Bool)) :
    emitted (keep (m := m) ell) (containerWord ground family ell d)
      (rows.map GreedyColumnSemantics.incidenceRow) (Encoding.encodeList id acc) =
      Encoding.encodeList id
        (((outputRows ground family.toFinset ell d rows).reverse.map
          GreedyColumnSemantics.incidenceRow) ++ acc) := by
  induction rows generalizing acc with
  | nil => simp [emitted, outputRows]
  | cons row rows ih =>
    by_cases h : row.card < ell
    · simp only [List.map_cons, emitted, emitWord, keep, decode_row,
        if_pos (by simp [h] : decide (row.card < ell) = true)]
      have hword : containerWord ground family ell d (GreedyColumnSemantics.incidenceRow row) =
          GreedyColumnSemantics.incidenceRow
            (GreedyContainers.container ground family.toFinset ell d row) := by
        simp only [containerWord, decode_row]
      rw [hword]
      change emitted (keep (m := m) ell) (containerWord ground family ell d)
        (rows.map GreedyColumnSemantics.incidenceRow)
        (Encoding.encodeList id
          (GreedyColumnSemantics.incidenceRow
            (GreedyContainers.container ground family.toFinset ell d row) :: acc)) = _
      rw [ih]
      simp [outputRows, h, List.reverse_cons, List.map_append, List.append_assoc]
    · simp only [List.map_cons, emitted, emitWord, keep, decode_row,
        if_neg (by simp [h] : ¬ decide (row.card < ell) = true)]
      rw [ih]
      simp [outputRows, h]

def outputWire {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) : List Bool :=
  Encoding.encodeList id (((outputRows ground rows.toFinset ell d rows).reverse).map
    GreedyColumnSemantics.incidenceRow)

def capacity (m r : ℕ) : ℕ := (2*m+2)*r+2

/-- The fixed record loop has a fully instantiated callback. Every accepted
fingerprint runs the actual greedy machine and every rejected one is erased. -/
theorem records_eval {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d D : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d D a)
    (hsource : a.stacks Native.Port.source = GreedyRoundProgram.familyWire rows)
    (houtput : a.stacks Native.Port.output = [false]) :
    ∃ n b, n ≤ 3 + rows.length *
        (6*m + callbackBudget m rows.length D (capacity m rows.length) ell d + 7) ∧
      Eval Native.recordsCommand n a b ∧ Ready ground rows ell d D b ∧
      b.stacks Native.Port.source = [] ∧
      b.stacks Native.Port.output = outputWire ground rows ell d := by
  let records := rows.map GreedyColumnSemantics.incidenceRow
  have hv : ∀ bits ∈ records, ValidRow rows bits := by
    intro bits hbits
    obtain ⟨target, ht, rfl⟩ := List.mem_map.mp hbits
    exact ⟨target, ht, rfl⟩
  have hw : ∀ bits ∈ records, bits.length = m :=
    GreedyColumnSemantics.incidenceRows_width rows
  have hcap : (Encoding.encodeList id records ++ []).length +
      (a.stacks Native.Port.output).length ≤ capacity m rows.length := by
    rw [houtput, List.append_nil]
    have hc := GreedyBoundedRecordLoop.initial_capacity m records hw
    simpa only [records, List.length_map, capacity] using hc.le
  obtain ⟨n, b, htime, hb, hvist, hcap', he⟩ := GreedyBoundedRecordLoop.iterate_run
    ports GreedyFingerprintCallbackProgram.command (fun _ => false)
    (fun _ => callbackBudget m rows.length D (capacity m rows.length) ell d)
    (Ready ground rows ell d D)
    (outputEffect Native.Port.output (keep (m := m) ell) (containerWord ground rows ell d))
    (ValidRow rows) Native.Port.output (capacity m rows.length)
    (callback_contract ground rows hn ell d D (capacity m rows.length) hsmall)
    records [] a hv ha hcap (a.regs 16) (a.regs 17) (a.regs 15)
  have hstart : RecordPrograms.state ports a (a.regs 16) (a.regs 17) (a.regs 15)
      (Encoding.encodeList id records ++ []) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa only [List.append_nil, records, GreedyRoundProgram.familyWire, ports, Native.ports] using hsource
    · exact ha.empty _ (by decide)
  have hout := visits_output Native.Port.output (keep (m := m) ell)
    (containerWord ground rows ell d) records a b hvist
  rw [houtput] at hout
  have hemit := emitted_rows ground rows ell d rows []
  simp only [Encoding.encodeList, List.append_nil] at hemit
  have hout' : b.stacks Native.Port.output = outputWire ground rows ell d := by
    exact hout.trans hemit
  rw [hstart, GreedyBoundedRecordLoop.unread_never] at he
  have hfalse : records.any (fun _ => false) = false := by simp
  rw [hfalse] at he
  have hbudget := GreedyBoundedRecordLoop.uniform_budget_le
    (callbackBudget m rows.length D (capacity m rows.length) ell d) m records
    (fun bits hbits => (hw bits hbits).le)
  refine ⟨n, RecordPrograms.state ports b false true false [] [], ?_, he,
    hb.record_state false true false [], ?_, ?_⟩
  · simp only [records, List.length_map] at hbudget htime
    omega
  · exact RecordPrograms.state_source ports b false true false [] []
  · exact (RecordPrograms.state_stack_frame ports b false true false [] []
      Native.Port.output (by decide) (by decide)).trans hout'

end Sudoku.GreedyAllFingerprintsCorrectness
