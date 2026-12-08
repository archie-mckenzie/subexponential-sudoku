import Sudoku.GreedyContainerProgram
import Sudoku.GreedyIndexLookupProgram
import Sudoku.CallWorkspace
import Sudoku.GreedySelectionBounds

/-!
A single fixed program selects the least score and looks up its vertex word.
The minimum program, its physical workspace cleanup, and the variable-length
record lookup execute in one linked command. Prepared score and vertex tables
are inputs to this subroutine; constructing those tables is charged separately.
-/

namespace Sudoku.GreedySelectVertexProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives Subexp

abbrev Data := State 9 10
abbrev Code := Cmd 9 10

def minimumStacks (i : Fin 8) : Fin 10 := ⟨i.val, by omega⟩
def lookupRegisters (i : Fin 3) : Fin 9 := ⟨i.val, by omega⟩
def lookupStacks : Fin 4 → Fin 10 := ![8, 0, 7, 9]

theorem minimumStacks_injective : Function.Injective minimumStacks := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin 10 => i.val) h

theorem lookupRegisters_injective : Function.Injective lookupRegisters := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun i : Fin 9 => i.val) h

theorem lookupStacks_injective : Function.Injective lookupStacks := by decide

def minimumState (d : MinimumProgram.Data) (vertices : List Bool) : Data :=
  ⟨d.regs, fun i => if h : i.val < 8 then d.stacks ⟨i.val, h⟩
    else if i = 8 then vertices else []⟩

abbrev select : Code :=
  .call (ProgramLinking.liftProgram MinimumProgram.program id minimumStacks)

abbrev cleanup : Code := CallWorkspace.reset 0 1 [0] [0, 1, 2]

abbrev lookup : Code := .call (ProgramLinking.liftProgram
  GreedyIndexLookupProgram.program lookupRegisters lookupStacks)

abbrev command : Code := .seq select (.seq cleanup lookup)
def program := compiled command 0 9

private theorem minimum_embedding (before after : MinimumProgram.Data)
    (vertices : List Bool) :
    embedState id minimumStacks (minimumState before vertices) after =
      minimumState after vertices := by
  apply embedState_eq id minimumStacks Function.injective_id minimumStacks_injective
  · intro i; rfl
  · intro i
    simp [minimumState, minimumStacks]
  · intro j hj
    exact False.elim (hj ⟨j, rfl⟩)
  · intro j hj
    have h : ¬j.val < 8 := by
      intro h
      apply hj
      exact ⟨⟨j.val, h⟩, by apply Fin.ext; rfl⟩
    simp [minimumState, h]

def cleaned (d : MinimumProgram.Data) (vertices : List Bool) : Data :=
  CallWorkspace.resetState 0 1 [0] [0, 1, 2] (minimumState d vertices)

theorem cleanup_eval (d : MinimumProgram.Data) (vertices : List Bool) :
    Eval cleanup (2 * (d.stacks 0).length + 6)
      (minimumState d vertices) (cleaned d vertices) := by
  have h := CallWorkspace.reset_eval (0 : Fin 9) 1 [0] [0, 1, 2]
    (minimumState d vertices)
  simpa [CallWorkspace.clearTime, minimumState, cleaned, Nat.add_assoc] using h

private theorem lookup_embedding (d : MinimumProgram.Data) (vertices : List Bool) :
    embedState lookupRegisters lookupStacks (cleaned d vertices)
      (GreedyIndexLookupProgram.data false false false vertices [] (d.stacks 7) []) =
        cleaned d vertices := by
  apply embedState_eq lookupRegisters lookupStacks lookupRegisters_injective lookupStacks_injective
  · intro i
    fin_cases i <;>
      simp [cleaned, lookupRegisters, GreedyIndexLookupProgram.data,
        CallWorkspace.resetState, RegisterResetProgram.cleared]
  · intro i
    fin_cases i <;>
      simp [cleaned, lookupStacks, GreedyIndexLookupProgram.data,
        CallWorkspace.reset_stack, minimumState]
  · intro j hj; rfl
  · intro j hj; rfl

def sourceBudget (first : List Bool) (rest : List (List Bool)) : ℕ :=
  500 * ((ProgramEncoding.encodeRecords (first :: rest)).length + 1) ^ 2

/-- One actual linked execution, including cleanup. The equality premise
identifies the selected record; it does not supply a machine trace or a cost. -/
theorem select_lookup_trace (first : List Bool) (scores : List (List Bool))
    (prior : List (List Bool)) (vertex : List Bool) (rest : List (List Bool))
    (hindex : (MinimumProgram.firstMinimum first scores).2 = prior.length) :
    ∃ n ≤ 3 * sourceBudget first scores +
        2 * (ProgramEncoding.encodeRecords (first :: scores)).length +
        GreedyIndexLookupProgram.prefixCost prior + 9 * vertex.length + 18,
      ∃ e : Data,
      Trace program n
        ((minimumState (MinimumProgram.inputState (first :: scores))
          (ProgramEncoding.encodeRecords (prior ++ vertex :: rest))).withPC
            (some program.entry)) (e.withPC none) ∧
      e.stacks 9 = vertex := by
  let wire := ProgramEncoding.encodeRecords (prior ++ vertex :: rest)
  obtain ⟨d, ⟨t, ht, htrace⟩, hselected⟩ := MinimumProgram.program_runsIn_input_length first scores
  have hselect := eval_call_lifted MinimumProgram.program id minimumStacks
    (minimumState (MinimumProgram.inputState (first :: scores)) wire)
    Function.injective_id minimumStacks_injective htrace
  rw [minimum_embedding, minimum_embedding] at hselect
  have hclean := cleanup_eval d wire
  have hlength : (d.stacks 7).length = prior.length := hselected.trans hindex
  have hlookupTrace := GreedyIndexLookupProgram.lookup_trace prior vertex rest []
    (d.stacks 7) [] false hlength
  simp only [List.append_nil] at hlookupTrace
  have hlookup := eval_call_lifted GreedyIndexLookupProgram.program
    lookupRegisters lookupStacks (cleaned d wire)
    lookupRegisters_injective lookupStacks_injective hlookupTrace
  change Eval lookup _
    (embedState lookupRegisters lookupStacks (cleaned d wire)
      (GreedyIndexLookupProgram.data false false false wire [] (d.stacks 7) [])) _ at hlookup
  rw [lookup_embedding] at hlookup
  have hall := compiled_halt_trace (hselect.seq (hclean.seq hlookup)) 0 9
  have hmem : (d.stacks 0).length ≤ dataBits (d.withPC (none : Option (Fin
      (StructuredCalls.size MinimumProgram.command + 1)))) := by
    exact Finset.single_le_sum (fun i _ => Nat.zero_le ((d.stacks i).length))
      (Finset.mem_univ 0)
  have hbits := trace_dataBits MinimumProgram.program htrace
  rw [GreedyContainerProgram.canonical_input, initial_dataBits] at hbits
  refine ⟨_, ?_, _, hall, ?_⟩
  · change t + (2 * (d.stacks 0).length + 6 +
      (GreedyIndexLookupProgram.prefixCost prior + 9 * vertex.length + 11)) + 1 ≤ _
    change t ≤ sourceBudget first scores at ht
    omega
  · exact embedState_stack lookupRegisters lookupStacks (cleaned d wire)
      (GreedyIndexLookupProgram.data false false false
        (Encoding.encodeList id rest) [] [] vertex) lookupStacks_injective 3

/-- The linked program executes on the established primitive machine with
one fixed compiler constant, independently of the input dimensions. -/
theorem select_lookup_primitive (first : List Bool) (scores : List (List Bool))
    (prior : List (List Bool)) (vertex : List Bool) (rest : List (List Bool))
    (hindex : (MinimumProgram.firstMinimum first scores).2 = prior.length) :
    ∃ e : Data,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (3 * sourceBudget first scores +
          2 * (ProgramEncoding.encodeRecords (first :: scores)).length +
          GreedyIndexLookupProgram.prefixCost prior + 9 * vertex.length + 18))
        (primitiveCfg program ((minimumState (MinimumProgram.inputState (first :: scores))
          (ProgramEncoding.encodeRecords (prior ++ vertex :: rest))).withPC
            (some program.entry)))
        (primitiveCfg program (e.withPC none)) ∧ e.stacks 9 = vertex := by
  obtain ⟨n, hn, e, ht, hout⟩ := select_lookup_trace first scores prior vertex rest hindex
  exact ⟨e, BitProgram.primitive_execution program ⟨n, hn, ht⟩, hout⟩

def vertexRecords {m : ℕ} (vertices : List (Fin m)) : List (List Bool) :=
  vertices.map (fun v => UnaryCompare.encode v.val)

def vertexWire {m : ℕ} (vertices : List (Fin m)) : List Bool :=
  ProgramEncoding.encodeRecords (vertexRecords vertices)

def bitBudget (scores vertices : List Bool) : ℕ :=
  1500 * (scores.length + 1) ^ 2 + 2 * scores.length + 5 * vertices.length + 18

/-- Exact agreement with the finite greedy query. Both input tables are
consumed by actual fixed subprograms, and the returned unary word names the
vertex itself, rather than merely its offset within the active list. -/
theorem select_query_trace {m : ℕ} (pool : Finset (Finset (Fin m)))
    (a : Fin m) (tail : List (Fin m)) (hsorted : (a :: tail).Pairwise (· ≤ ·)) :
    ∃ n ≤ bitBudget (GreedyContainerProgram.preparedInput pool (a :: tail))
        (vertexWire (a :: tail)), ∃ e : Data,
      Trace program n
        ((minimumState (MinimumProgram.inputState
          (GreedyContainerProgram.degreeRecords pool (a :: tail)))
          (vertexWire (a :: tail))).withPC (some program.entry)) (e.withPC none) ∧
      e.stacks 9 = UnaryCompare.encode
        (GreedyContainers.query (a :: tail).toFinset pool (by simp)).val := by
  let score := GreedyContainers.degree pool
  let q := GreedyContainers.query (a :: tail).toFinset pool (by simp)
  obtain ⟨k, hk, hkindex, hklookup⟩ := MinimumProgram.indexChoice_lookup score 0 a tail
  have hchosen : (MinimumProgram.indexChoice score 0 a tail).2 = q :=
    (MinimumProgram.indexChoice_value score 0 a tail).trans
      (GreedyContainerProgram.choose_eq_query pool a tail hsorted)
  rw [hchosen] at hklookup
  obtain ⟨prior, rest, hsplit, hprefix⟩ :=
    GreedySelectionBounds.split_of_getElem? (a :: tail) k q hklookup
  have hindex : (MinimumProgram.firstMinimum (UnaryCompare.encode (score a))
      (tail.map (fun v => UnaryCompare.encode (score v)))).2 =
        (vertexRecords prior).length := by
    rw [MinimumProgram.firstMinimum_eq_chooseMin]
    simp only [UnaryCompare.encode_length]
    rw [MinimumProgram.chooseTagged_indexChoice]
    simpa [vertexRecords, hprefix] using hkindex
  obtain ⟨n, hn, e, ht, hout⟩ := select_lookup_trace
    (UnaryCompare.encode (score a)) (tail.map (fun v => UnaryCompare.encode (score v)))
    (vertexRecords prior) (UnaryCompare.encode q.val) (vertexRecords rest) hindex
  have hwire : ProgramEncoding.encodeRecords
      (vertexRecords prior ++ UnaryCompare.encode q.val :: vertexRecords rest) =
      vertexWire (a :: tail) := by
    rw [vertexWire, hsplit]
    simp [vertexRecords]
  rw [hwire] at ht
  have hl := GreedySelectionBounds.lookup_cost_le_encodedLength
    (vertexRecords prior) (UnaryCompare.encode q.val) (vertexRecords rest)
  change GreedyIndexLookupProgram.prefixCost (vertexRecords prior) +
    9 * (UnaryCompare.encode q.val).length + 11 ≤
      5 * (ProgramEncoding.encodeRecords
        (vertexRecords prior ++ UnaryCompare.encode q.val :: vertexRecords rest)).length + 11 at hl
  rw [hwire] at hl
  refine ⟨n, ?_, e, ht, hout⟩
  change n ≤ 1500 * ((ProgramEncoding.encodeRecords
    (UnaryCompare.encode (score a) :: tail.map (fun v => UnaryCompare.encode (score v)))).length + 1)^2 +
    2 * (ProgramEncoding.encodeRecords
      (UnaryCompare.encode (score a) :: tail.map (fun v => UnaryCompare.encode (score v)))).length +
    5 * (vertexWire (a :: tail)).length + 18
  unfold sourceBudget at hn
  omega

theorem vertexWire_length_le {m : ℕ} (vertices : List (Fin m)) :
    (vertexWire vertices).length ≤ 1 + (2 * m + 2) * vertices.length := by
  have h := Encoding.length_encodeList_upper id (vertexRecords vertices) m (by
    intro row hrow
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
    simpa [UnaryCompare.encode] using v.isLt.le)
  simpa [vertexWire, ProgramEncoding.encodeRecords, vertexRecords] using h

/-- A polynomial bound in the two finite dimensions, including record
escaping, physical scratch erasure and record-index decoding. -/
theorem bitBudget_le {m : ℕ} (pool : Finset (Finset (Fin m))) (vertices : List (Fin m)) :
    bitBudget (GreedyContainerProgram.preparedInput pool vertices) (vertexWire vertices) ≤
      1500 * (2 + (2 * pool.card + 2) * vertices.length)^2 +
        2 * (1 + (2 * pool.card + 2) * vertices.length) +
        5 * (1 + (2 * m + 2) * vertices.length) + 18 := by
  have hs := GreedySelectionBounds.preparedInput_length_le pool vertices
  have hv := vertexWire_length_le vertices
  unfold bitBudget
  have hp := Nat.pow_le_pow_left (by omega :
    (GreedyContainerProgram.preparedInput pool vertices).length + 1 ≤
      2 + (2 * pool.card + 2) * vertices.length) 2
  omega

theorem select_query_primitive {m : ℕ} (pool : Finset (Finset (Fin m)))
    (a : Fin m) (tail : List (Fin m)) (hsorted : (a :: tail).Pairwise (· ≤ ·)) :
    ∃ e : Data,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * bitBudget
          (GreedyContainerProgram.preparedInput pool (a :: tail)) (vertexWire (a :: tail)))
        (primitiveCfg program ((minimumState (MinimumProgram.inputState
          (GreedyContainerProgram.degreeRecords pool (a :: tail)))
          (vertexWire (a :: tail))).withPC (some program.entry)))
        (primitiveCfg program (e.withPC none)) ∧
      e.stacks 9 = UnaryCompare.encode
        (GreedyContainers.query (a :: tail).toFinset pool (by simp)).val := by
  obtain ⟨n, hn, e, ht, hout⟩ := select_query_trace pool a tail hsorted
  exact ⟨e, BitProgram.primitive_execution program ⟨n, hn, ht⟩, hout⟩

end Sudoku.GreedySelectVertexProgram
