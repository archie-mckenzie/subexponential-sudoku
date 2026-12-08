import Sudoku.GreedyAllFingerprintsProgram

/-!
Storage accounting for the concrete outer fingerprint pass. The unread source
and growing output have a separate conserved capacity. `coreBits` measures all
other physical stacks, including workspace and persistent parameter words.
These are identities and bounds on the actual Boolean-stack configurations;
they do not assign execution time to a semantic operation.
-/

namespace Sudoku.GreedyFingerprintStorage

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyAllFingerprintsProgram

abbrev Data := GreedyRoundProgram.Data

def coreStacks (a : Data) : Fin 64 → List Bool :=
  Function.update (Function.update a.stacks Native.Port.source []) Native.Port.output []

def coreBits (a : Data) : ℕ := stackBits (coreStacks a)

/-- The two separately tracked stream lengths complete the full live-bit
count, with no subtraction or truncated arithmetic. -/
theorem decomposition (a : Data) :
    coreBits a + (a.stacks Native.Port.source).length +
      (a.stacks Native.Port.output).length = stackBits a.stacks := by
  have hs := stackBits_update a.stacks Native.Port.source []
  have ho := stackBits_update (Function.update a.stacks Native.Port.source []) Native.Port.output []
  simp only [List.length_nil, Nat.add_zero] at hs
  simp only [Function.update_of_ne (by decide : Native.Port.output ≠ Native.Port.source),
    List.length_nil, Nat.add_zero] at ho
  change coreBits a + (a.stacks Native.Port.output).length =
    stackBits (Function.update a.stacks Native.Port.source []) at ho
  omega

abbrev recordState (base : Data) (tag present found : Bool)
    (tail payload : List Bool) : Data :=
  RecordPrograms.state Native.ports.records base tag present found tail payload

theorem record_source (base : Data) (tag present found : Bool)
    (tail payload : List Bool) :
    (recordState base tag present found tail payload).stacks Native.Port.source = tail :=
  RecordPrograms.state_source Native.ports.records base tag present found tail payload

theorem record_payload (base : Data) (tag present found : Bool)
    (tail payload : List Bool) :
    (recordState base tag present found tail payload).stacks GreedyRoundProgram.Port.target =
      payload :=
  RecordPrograms.state_payload Native.ports.records base tag present found tail payload

theorem record_output (base : Data) (tag present found : Bool)
    (tail payload : List Bool) :
    (recordState base tag present found tail payload).stacks Native.Port.output =
      base.stacks Native.Port.output :=
  RecordPrograms.state_stack_frame Native.ports.records base tag present found tail payload
    Native.Port.output (by decide) (by decide)

/-- Parser state replacement changes only its source and payload stack
lengths; register flag changes contribute no Boolean-stack bits. -/
theorem record_stackBits (base : Data) (tag present found : Bool)
    (tail payload : List Bool) :
    stackBits (recordState base tag present found tail payload).stacks +
      (base.stacks Native.Port.source).length +
      (base.stacks GreedyRoundProgram.Port.target).length =
      stackBits base.stacks + tail.length + payload.length := by
  have hs := stackBits_update base.stacks Native.Port.source tail
  have hp := stackBits_update (Function.update base.stacks Native.Port.source tail)
    GreedyRoundProgram.Port.target payload
  simp only [Function.update_of_ne
    (by decide : GreedyRoundProgram.Port.target ≠ Native.Port.source)] at hp
  change stackBits (Function.update (Function.update base.stacks Native.Port.source tail)
      GreedyRoundProgram.Port.target payload) +
    (base.stacks Native.Port.source).length +
    (base.stacks GreedyRoundProgram.Port.target).length = _
  omega

/-- The source stream disappears from the core accounting. Only the parser's
payload replacement changes `coreBits`, exactly by its actual word length. -/
theorem record_coreBits (base : Data) (tag present found : Bool)
    (tail payload : List Bool) :
    coreBits (recordState base tag present found tail payload) +
      (base.stacks GreedyRoundProgram.Port.target).length =
      coreBits base + payload.length := by
  have hb := decomposition base
  have hr := decomposition (recordState base tag present found tail payload)
  have hs := record_stackBits base tag present found tail payload
  rw [record_source, record_output] at hr
  omega

theorem record_coreBits_empty (base : Data) (tag present found : Bool)
    (tail payload : List Bool) (hempty : base.stacks GreedyRoundProgram.Port.target = []) :
    coreBits (recordState base tag present found tail payload) = coreBits base + payload.length := by
  have h := record_coreBits base tag present found tail payload
  simpa only [hempty, List.length_nil, Nat.add_zero] using h

/-- A fixed core allowance plus the conserved source/output capacity bounds
the actual callback entry, including its newly parsed width-sized payload. -/
theorem record_live_le (base : Data) (tag present found : Bool)
    (tail payload : List Bool) (coreCapacity streamCapacity width : ℕ)
    (hempty : base.stacks GreedyRoundProgram.Port.target = [])
    (hcore : coreBits base ≤ coreCapacity)
    (hstreams : tail.length + (base.stacks Native.Port.output).length ≤ streamCapacity)
    (hwidth : payload.length ≤ width) :
    stackBits (recordState base tag present found tail payload).stacks ≤
      coreCapacity + streamCapacity + width := by
  have hd := decomposition (recordState base tag present found tail payload)
  rw [record_source, record_output, record_coreBits_empty base tag present found tail payload hempty]
    at hd
  omega

theorem callback_live_le (base : Data) (bits tail : List Bool)
    (coreCapacity streamCapacity width : ℕ)
    (hempty : base.stacks GreedyRoundProgram.Port.target = [])
    (hcore : coreBits base ≤ coreCapacity)
    (hstreams : tail.length + (base.stacks Native.Port.output).length ≤ streamCapacity)
    (hwidth : bits.length ≤ width) :
    stackBits (RecordPrograms.state Native.ports.records base false true false
      tail bits.reverse).stacks ≤ coreCapacity + streamCapacity + width := by
  exact record_live_le base false true false tail bits.reverse coreCapacity streamCapacity width
    hempty hcore hstreams (by simpa only [List.length_reverse] using hwidth)

/-- Once each callback physically erases its workspace, the core count is
unchanged. Both stream ports are excluded, so this requires no source or
output framing hypothesis. -/
theorem coreBits_eq_of_cleanup (a b : Data)
    (ha : ∀ j ∈ Native.completedScratch, a.stacks j = [])
    (hb : ∀ j ∈ Native.completedScratch, b.stacks j = [])
    (hframe : ∀ j, j ∉ Native.completedScratch → j ≠ Native.Port.output →
      j ≠ Native.Port.source → b.stacks j = a.stacks j) :
    coreBits b = coreBits a := by
  apply congrArg stackBits
  funext j
  by_cases hs : j = Native.Port.source
  · subst j
    simp only [coreStacks, Function.update_of_ne
      (by decide : Native.Port.source ≠ Native.Port.output), Function.update_same]
  by_cases ho : j = Native.Port.output
  · subst j
    simp [coreStacks]
  change Function.update (Function.update b.stacks Native.Port.source []) Native.Port.output [] j =
    Function.update (Function.update a.stacks Native.Port.source []) Native.Port.output [] j
  simp only [Function.update_of_ne ho, Function.update_of_ne hs]
  by_cases hz : j ∈ Native.completedScratch
  · rw [ha j hz, hb j hz]
  · exact hframe j hz ho hs

/-- At a callback boundary, the parser's payload port belongs to the erased
workspace. Consequently, framing the concrete callback entry outside that
workspace suffices to preserve the original base state's core storage. -/
theorem callback_coreBits_eq (base next : Data) (tag present found : Bool)
    (tail payload : List Bool)
    (hbase : ∀ j ∈ Native.completedScratch, base.stacks j = [])
    (hnext : ∀ j ∈ Native.completedScratch, next.stacks j = [])
    (hframe : ∀ j, j ∉ Native.completedScratch → j ≠ Native.Port.output →
      j ≠ Native.Port.source →
      next.stacks j = (recordState base tag present found tail payload).stacks j) :
    coreBits next = coreBits base := by
  apply coreBits_eq_of_cleanup base next hbase hnext
  intro j hj ho hs
  have hp : j ≠ GreedyRoundProgram.Port.target := by
    intro heq
    subst j
    exact hj (by decide)
  exact (hframe j hj ho hs).trans
    (RecordPrograms.state_stack_frame Native.ports.records base tag present found tail payload j hs hp)

end Sudoku.GreedyFingerprintStorage
