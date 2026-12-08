import Sudoku.GreedyAllFingerprintsCorrectness

/-!
The full fixed all-fingerprint instruction table, including its paid output
terminator and copy of the materialized family. The callback is already
instantiated by the actual greedy machine in the imported correctness proof.
The source bound below is transported to the primitive Boolean-tape machine
with the fixed compiler overhead of this one program.
-/

namespace Sudoku.GreedyAllFingerprintsExecution

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyAllFingerprintsProgram GreedyAllFingerprintsCorrectness

abbrev Data := GreedyRoundProgram.Data

def flagged (a : Data) : Data := (StructuredProgram.Atom.set 0 false).eval a

def outputStarted (a : Data) : Data :=
  (StructuredProgram.Atom.push Native.Port.output 0).eval (flagged a)

def prepared (a : Data) : Data :=
  afterCopy (outputStarted a) GreedyRoundProgram.Port.family Native.Port.source 0 1

theorem outputStarted_stacks (a : Data) :
    (outputStarted a).stacks =
      Function.update a.stacks Native.Port.output (false :: a.stacks Native.Port.output) := by
  simp [outputStarted, flagged, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]

theorem outputStarted_frame (a : Data) (j : Fin 64) (hj : j ≠ Native.Port.output) :
    (outputStarted a).stacks j = a.stacks j := by
  rw [outputStarted_stacks, Function.update_of_ne hj]

theorem prepared_frame (a : Data) (j : Fin 64)
    (hs : j ≠ Native.Port.source) (ho : j ≠ Native.Port.output) :
    (prepared a).stacks j = a.stacks j := by
  simp only [prepared, afterCopy, StackRoutines.copyStacks, Function.update_of_ne hs]
  exact outputStarted_frame a j ho

theorem outputStarted_ready {m : ℕ} {ground : Finset (Fin m)}
    {rows : List (Finset (Fin m))} {ell d D : ℕ} {a : Data}
    (ha : Ready ground rows ell d D a) : Ready ground rows ell d D (outputStarted a) := by
  apply ha.stream_frame
  intro j _ ho
  exact outputStarted_frame a j ho

theorem prepared_ready {m : ℕ} {ground : Finset (Fin m)}
    {rows : List (Finset (Fin m))} {ell d D : ℕ} {a : Data}
    (ha : Ready ground rows ell d D a) : Ready ground rows ell d D (prepared a) :=
  ha.stream_frame (prepared_frame a)

theorem prepared_source {m : ℕ} (rows : List (Finset (Fin m))) (a : Data)
    (hf : a.stacks GreedyRoundProgram.Port.family = GreedyRoundProgram.familyWire rows)
    (hs : a.stacks Native.Port.source = []) :
    (prepared a).stacks Native.Port.source = GreedyRoundProgram.familyWire rows := by
  have hfamily := outputStarted_frame a GreedyRoundProgram.Port.family (by decide)
  have hsource := outputStarted_frame a Native.Port.source (by decide)
  simp only [prepared, afterCopy, StackRoutines.copyStacks, Function.update_same,
    hfamily, hsource, hf, hs, List.append_nil]

theorem prepared_output (a : Data) (ho : a.stacks Native.Port.output = []) :
    (prepared a).stacks Native.Port.output = [false] := by
  simp only [prepared, afterCopy, StackRoutines.copyStacks,
    Function.update_of_ne (by decide : Native.Port.output ≠ Native.Port.source),
    outputStarted_stacks, Function.update_same, ho]

/-- All costs in this expression come from actual set, push, copy, parser,
cardinality-filter, greedy-controller, serialization, and erasure executions. -/
def budget (m r D ell d : ℕ) : ℕ :=
  7 * ((2*m+2)*r+1) + 10 +
    r * (6*m + callbackBudget m r D (capacity m r) ell d + 7)

/-- Execution of the complete native command. The machine code is fixed;
the dimension, family, threshold, and availability set are represented data. -/
theorem command_eval {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d D : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d D a)
    (hsource : a.stacks Native.Port.source = [])
    (houtput : a.stacks Native.Port.output = []) :
    ∃ n b, n ≤ budget m rows.length D ell d ∧
      Eval Native.command n a b ∧ Ready ground rows ell d D b ∧
      b.stacks Native.Port.source = [] ∧
      b.stacks Native.Port.output = outputWire ground rows ell d := by
  have hset : Eval (GreedyRoundProgram.atom (.set 0 false)) 1 a (flagged a) :=
    Eval.base (StructuredProgram.Eval.atom (.set 0 false) a)
  have hpush : Eval (GreedyRoundProgram.atom (.push Native.Port.output 0)) 1
      (flagged a) (outputStarted a) :=
    Eval.base (StructuredProgram.Eval.atom (.push Native.Port.output 0) (flagged a))
  have hready := outputStarted_ready ha
  have hcopy := GreedyRoundProgram.copy_eval GreedyRoundProgram.Port.family Native.Port.source
    (outputStarted a) (by decide) (by decide) (by decide) hready.temporary
  have hcopy' : Eval (GreedyRoundProgram.copy GreedyRoundProgram.Port.family Native.Port.source)
      (7 * (GreedyRoundProgram.familyWire rows).length + 5) (outputStarted a) (prepared a) := by
    simpa only [hready.family, prepared] using hcopy
  obtain ⟨n, b, hn', he, hb, hbs, hbo⟩ := records_eval ground rows hn ell d D hsmall
    (prepared a) (prepared_ready ha) (prepared_source rows a ha.family hsource)
    (prepared_output a houtput)
  refine ⟨1 + (1 + ((7 * (GreedyRoundProgram.familyWire rows).length + 5) + n)), b,
    ?_, hset.seq (hpush.seq (hcopy'.seq he)), hb, hbs, hbo⟩
  rw [GreedyRoundInvariant.familyWire_length]
  unfold budget
  omega

/-- The compiled finite instruction table adds exactly its final halt to
the measured source execution. -/
theorem program_trace {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d D : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d D a)
    (hsource : a.stacks Native.Port.source = [])
    (houtput : a.stacks Native.Port.output = []) :
    ∃ n b, n ≤ budget m rows.length D ell d + 1 ∧
      Ready ground rows ell d D b ∧ b.stacks Native.Port.source = [] ∧
      b.stacks Native.Port.output = outputWire ground rows ell d ∧
      Trace Native.program n (a.withPC (some Native.program.entry)) (b.withPC none) := by
  obtain ⟨n, b, hn', he, hb, hbs, hbo⟩ :=
    command_eval ground rows hn ell d D hsmall a ha hsource houtput
  exact ⟨n + 1, b, by omega, hb, hbs, hbo,
    compiled_halt_trace he GreedyRoundProgram.Port.family Native.Port.output⟩

/-- The same fixed program executes on the existing primitive machine.
Its compiler factor is constant for every board dimension and recovery query. -/
theorem primitive_execution {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d D : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d D a)
    (hsource : a.stacks Native.Port.source = [])
    (houtput : a.stacks Native.Port.output = []) :
    ∃ b, Ready ground rows ell d D b ∧ b.stacks Native.Port.source = [] ∧
      b.stacks Native.Port.output = outputWire ground rows ell d ∧
      Computation.RunsIn (primitive Native.program).step
        (primitiveOverhead Native.program * (budget m rows.length D ell d + 1))
        (primitiveCfg Native.program (a.withPC (some Native.program.entry)))
        (primitiveCfg Native.program (b.withPC none)) := by
  obtain ⟨n, b, hn', hb, hbs, hbo, ht⟩ :=
    program_trace ground rows hn ell d D hsmall a ha hsource houtput
  exact ⟨b, hb, hbs, hbo, BitProgram.primitive_execution Native.program ⟨n, hn', ht⟩⟩

/-- Serialization follows the actual stack order. The rows need not be
deduplicated, since the downstream enumerator may visit a container twice. -/
def outputRecords {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) : List (List Bool) :=
  ((outputRows ground rows.toFinset ell d rows).reverse).map GreedyColumnSemantics.incidenceRow

theorem outputWire_eq {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) :
    outputWire ground rows ell d = Encoding.encodeList id (outputRecords ground rows ell d) := rfl

theorem outputRecords_length_le {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) :
    (outputRecords ground rows ell d).length ≤ rows.length := by
  simpa only [outputRecords, List.length_map, List.length_reverse] using
    outputRows_length_le ground rows.toFinset ell d rows

/-- Decoding the emitted rows gives exactly the previously formalized
finite family of greedy containers. This is a representation theorem, not
an extra uncharged decoding step in the executing program. -/
theorem outputRecords_toFinset {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) :
    ((outputRecords ground rows ell d).map (decode (m := m))).toFinset =
      GreedyContainers.containers ground rows.toFinset ell d := by
  have hd : (outputRecords ground rows ell d).map (decode (m := m)) =
      (outputRows ground rows.toFinset ell d rows).reverse := by
    simp [outputRecords, List.map_map, Function.comp_def]
  rw [hd]
  simpa only [List.toFinset_reverse] using
    outputRows_toFinset ground rows.toFinset ell d rows rfl

theorem outputWire_readRecords {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) :
    ProgramEncoding.readRecords (outputWire ground rows ell d) =
      some (outputRecords ground rows ell d, []) := by
  exact ProgramEncoding.readRecords_encodeRecords (outputRecords ground rows ell d)

/-- An actual primitive execution whose output tape represents precisely
the finite container family consumed by the Sudoku backend. -/
theorem primitive_containers {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d D : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d D a)
    (hsource : a.stacks Native.Port.source = [])
    (houtput : a.stacks Native.Port.output = []) :
    ∃ (b : Data) (records : List (List Bool)), records.length ≤ rows.length ∧
      b.stacks Native.Port.output = Encoding.encodeList id records ∧
      (records.map (decode (m := m))).toFinset =
        GreedyContainers.containers ground rows.toFinset ell d ∧
      Computation.RunsIn (primitive Native.program).step
        (primitiveOverhead Native.program * (budget m rows.length D ell d + 1))
        (primitiveCfg Native.program (a.withPC (some Native.program.entry)))
        (primitiveCfg Native.program (b.withPC none)) := by
  obtain ⟨b, _, _, hout, he⟩ := primitive_execution ground rows hn ell d D hsmall a ha hsource houtput
  exact ⟨b, outputRecords ground rows ell d, outputRecords_length_le ground rows ell d,
    hout, outputRecords_toFinset ground rows ell d, he⟩

end Sudoku.GreedyAllFingerprintsExecution
