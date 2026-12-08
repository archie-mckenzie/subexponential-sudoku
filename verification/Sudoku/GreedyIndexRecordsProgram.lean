import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import OAI.Algorithms.SubexponentialSAT.ProgramEncoding
import OAI.Algorithms.SubexponentialSAT.StackRoutines

/-!
A fixed instruction table converts a Boolean mask to the framed list of
false-unary indices of its true positions. The position counter and every
frame are produced by actual stack operations; neither the control graph
nor the register and stack counts depend on the mask width.
-/

namespace Sudoku.GreedyIndexRecordsProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

abbrev Regs := Fin 4 → Bool

def regs (v p : Bool) : Regs := ![v, p, false, true]

def stackWords (source counter tmp out : List Bool) : Fin 4 → List Bool :=
  ![source, counter, tmp, out]

def cfg (q : Fin 23) (v p : Bool) (source counter tmp out : List Bool) : Cfg 4 4 23 :=
  ⟨some q, regs v p, stackWords source counter tmp out⟩

def program : Program 4 4 23 where
  inputStack := 0
  outputStack := 0
  entry := 0
  code q := match q.val with
    | 0 => .set 2 false 1
    | 1 => .set 3 true 2
    | 2 => .pop 0 0 1 3
    | 3 => .branch 1 4 18
    | 4 => .branch 0 5 16
    | 5 => .push 3 3 6
    | 6 => .pop 1 0 1 7
    | 7 => .branch 1 8 11
    | 8 => .push 3 3 9
    | 9 => .push 3 2 10
    | 10 => .push 2 2 6
    | 11 => .push 3 2 12
    | 12 => .pop 2 0 1 13
    | 13 => .branch 1 14 16
    | 14 => .push 1 0 12
    | 16 => .push 1 2 2
    | 18 => .push 3 2 19
    | 19 => .pop 3 0 1 20
    | 20 => .branch 1 21 22
    | 21 => .push 0 0 19
    | _ => .halt

def unary (k : ℕ) : List Bool := List.replicate k false

def pairs (k : ℕ) : List Bool := (List.replicate k [false, true]).flatten

theorem pairs_succ (k : ℕ) : pairs (k + 1) = pairs k ++ [false, true] := by
  simp [pairs, List.replicate_succ']

def record (k : ℕ) : List Bool := true :: Encoding.frame (unary k)

def records : ℕ → List Bool → List (List Bool)
  | _, [] => []
  | k, b :: bs => if b then unary k :: records (k + 1) bs else records (k + 1) bs

def selectedIndices : ℕ → List Bool → List ℕ
  | _, [] => []
  | k, b :: bs => if b then k :: selectedIndices (k + 1) bs else selectedIndices (k + 1) bs

theorem records_eq_map (k : ℕ) (mask : List Bool) :
    records k mask = (selectedIndices k mask).map unary := by
  induction mask generalizing k with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [records, selectedIndices, ih]

theorem selectedIndices_lower (k : ℕ) (mask : List Bool) (i : ℕ)
    (hi : i ∈ selectedIndices k mask) : k ≤ i := by
  induction mask generalizing k with
  | nil => simp [selectedIndices] at hi
  | cons b bs ih =>
    cases b with
    | false =>
      have h := ih (k + 1) (by simpa [selectedIndices] using hi)
      omega
    | true =>
      rcases List.mem_cons.mp (show i ∈ k :: selectedIndices (k + 1) bs from hi) with h | h
      · omega
      · have hh := ih (k + 1) h; omega

theorem selectedIndices_sorted (k : ℕ) (mask : List Bool) :
    (selectedIndices k mask).Pairwise (· < ·) := by
  induction mask generalizing k with
  | nil => simp [selectedIndices]
  | cons b bs ih =>
    cases b with
    | false => simpa [selectedIndices] using ih (k + 1)
    | true =>
      apply List.pairwise_cons.mpr
      exact ⟨fun i hi => Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
        (selectedIndices_lower (k + 1) bs i hi), ih (k + 1)⟩

theorem selectedIndices_mem (k : ℕ) (mask : List Bool) (i : ℕ) :
    k + i ∈ selectedIndices k mask ↔ mask[i]? = some true := by
  induction mask generalizing k i with
  | nil => simp [selectedIndices]
  | cons b bs ih =>
    cases i with
    | zero =>
      cases b with
      | false =>
        simp only [Nat.add_zero, selectedIndices, Bool.false_eq_true, ↓reduceIte,
          List.getElem?_cons_zero, Bool.false_eq_true, Option.some.injEq, iff_false]
        intro h
        have hh := selectedIndices_lower (k + 1) bs k h
        omega
      | true => simp [selectedIndices]
    | succ i =>
      have hne : k + (i + 1) ≠ k := by omega
      have hne' : (k + 1) + i ≠ k := by omega
      have heq : k + (i + 1) = (k + 1) + i := by omega
      cases b <;> simp [selectedIndices, hne, heq, hne', ih]

def wirePrefix : ℕ → List Bool → List Bool
  | _, [] => []
  | k, b :: bs => if b then record k ++ wirePrefix (k + 1) bs else wirePrefix (k + 1) bs

def scanCost : ℕ → List Bool → ℕ
  | _, [] => 0
  | k, b :: bs => (if b then 8 * k + 10 else 4) + scanCost (k + 1) bs

/-- Output order is the input coordinate order, with exactly the true
positions retained. The unary payload is the actual position number. -/
theorem records_eq_filterMap (k : ℕ) (mask : List Bool) :
    records k mask = (mask.zipIdx k).filterMap
      (fun bi => if bi.1 then some (unary bi.2) else none) := by
  induction mask generalizing k with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [records, ih]

@[simp] theorem unary_length (k : ℕ) : (unary k).length = k := by simp [unary]

theorem record_reverse (k : ℕ) : (record k).reverse = false :: pairs k ++ [true] := by
  have h : (Encoding.frame (unary k)).reverse = false :: pairs k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show unary (k + 1) = false :: unary k by simp [unary, List.replicate_succ]]
      simp only [Encoding.frame_cons, List.reverse_cons, List.append_assoc, ih, pairs_succ]
      simp
  simpa [record, List.reverse_cons] using congrArg (fun xs => xs ++ [true]) h

theorem prefix_encoding (k : ℕ) (mask : List Bool) :
    wirePrefix k mask ++ [false] = ProgramEncoding.encodeRecords (records k mask) := by
  induction mask generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [wirePrefix, records, ProgramEncoding.encodeRecords,
      Encoding.encodeList, record, List.append_assoc, ih]

theorem emit_round (k : ℕ) (v p : Bool) (source tmp out : List Bool) :
    Trace program 5 (cfg 6 v p source (unary (k + 1)) tmp out)
      (cfg 6 false true source (unary k) (false :: tmp) (false :: true :: out)) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords,
    unary, List.replicate_succ, readRegs]
  constructor
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

theorem emit_end (v p : Bool) (source tmp out : List Bool) :
    Trace program 2 (cfg 6 v p source [] tmp out)
      (cfg 11 false false source [] tmp out) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords, readRegs]
  congr 2
  funext i; fin_cases i <;> simp

theorem emit_loop (k : ℕ) (v p : Bool) (source tmp out : List Bool) :
    Trace program (5 * k + 2) (cfg 6 v p source (unary k) tmp out)
      (cfg 11 false false source [] (unary k ++ tmp) (pairs k ++ out)) := by
  induction k generalizing v p tmp out with
  | zero => simpa [unary, pairs] using emit_end v p source tmp out
  | succ k ih =>
    have h := (emit_round k v p source tmp out).trans
      (ih false true (false :: tmp) (false :: true :: out))
    convert h using 1 <;>
      simp [unary, pairs, List.replicate_succ', List.append_assoc, Nat.mul_add] <;> omega

theorem restore (k : ℕ) (source out : List Bool) :
    Trace program (3 * k + 2) (cfg 12 false false source [] (unary k) out)
      (cfg 16 false false source (unary k) [] out) := by
  have h := StackRoutines.transfer_trace program (2 : Fin 4) 1 (0 : Fin 4) 1
    12 13 14 16 (by decide) (by decide) rfl rfl rfl
    (regs false false) (stackWords source [] (unary k) out)
  have hend : StackRoutines.transferResult 16 2 1 0 1
      (regs false false) (stackWords source [] (unary k) out) =
      cfg 16 false false source (unary k) [] out := by
    unfold StackRoutines.transferResult cfg
    congr 1
    · funext i; fin_cases i <;> simp [regs, readRegs]
    · funext i; fin_cases i <;> simp [StackRoutines.transferResult,
        StackRoutines.transferStacks, stackWords, unary]
  rw [hend] at h
  simpa [cfg, stackWords, unary] using h

theorem emit_record (k : ℕ) (v p : Bool) (source out : List Bool) :
    Trace program (8 * k + 6) (cfg 5 v p source (unary k) [] out)
      (cfg 16 false false source (unary k) [] ((record k).reverse ++ out)) := by
  have htag : Trace program 1 (cfg 5 v p source (unary k) [] out)
      (cfg 6 v p source (unary k) [] (true :: out)) := by
    apply Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords]
    funext i; fin_cases i <;> simp
  have hclose : Trace program 1
      (cfg 11 false false source [] (unary k) (pairs k ++ true :: out))
      (cfg 12 false false source [] (unary k) (false :: pairs k ++ true :: out)) := by
    apply Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords]
    funext i; fin_cases i <;> simp
  have hloop : Trace program (5 * k + 2)
      (cfg 6 v p source (unary k) [] (true :: out))
      (cfg 11 false false source [] (unary k) (pairs k ++ true :: out)) := by
    simpa using emit_loop k v p source [] (true :: out)
  have h := htag.trans (hloop.trans
    (hclose.trans (restore k source (false :: pairs k ++ true :: out))))
  convert h using 1 <;> first | omega | simp [record_reverse, List.append_assoc]

theorem false_round (k : ℕ) (v p : Bool) (source out : List Bool) :
    Trace program 4 (cfg 2 v p (false :: source) (unary k) [] out)
      (cfg 2 false true source (unary (k + 1)) [] out) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords,
    unary, List.replicate_succ, readRegs]
  constructor
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

theorem true_round (k : ℕ) (v p : Bool) (source out : List Bool) :
    Trace program (8 * k + 10) (cfg 2 v p (true :: source) (unary k) [] out)
      (cfg 2 false false source (unary (k + 1)) [] ((record k).reverse ++ out)) := by
  have hstart : Trace program 3 (cfg 2 v p (true :: source) (unary k) [] out)
      (cfg 5 true true source (unary k) [] out) := by
    apply Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords, readRegs]
    constructor
    · funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp
  have hend : Trace program 1
      (cfg 16 false false source (unary k) [] ((record k).reverse ++ out))
      (cfg 2 false false source (unary (k + 1)) [] ((record k).reverse ++ out)) := by
    apply Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords,
      unary, List.replicate_succ]
    all_goals (funext i; fin_cases i <;> simp)
  have h := hstart.trans ((emit_record k true true source out).trans hend)
  convert h using 1 <;> omega

theorem scan_end (k : ℕ) (v p : Bool) (out : List Bool) :
    Trace program 2 (cfg 2 v p [] (unary k) [] out)
      (cfg 18 false false [] (unary k) [] out) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords, readRegs]
  congr 2
  funext i; fin_cases i <;> simp

theorem scan_trace (k : ℕ) (mask : List Bool) (v p : Bool) (out : List Bool) :
    Trace program (scanCost k mask + 2) (cfg 2 v p mask (unary k) [] out)
      (cfg 18 false false [] (unary (k + mask.length)) [] ((wirePrefix k mask).reverse ++ out)) := by
  induction mask generalizing k v p out with
  | nil => simpa [scanCost, wirePrefix] using scan_end k v p out
  | cons b bs ih =>
    cases b with
    | false =>
      have h := (false_round k v p bs out).trans (ih (k + 1) false true out)
      simpa [scanCost, wirePrefix, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    | true =>
      have h := (true_round k v p bs out).trans
        (ih (k + 1) false false ((record k).reverse ++ out))
      simpa [scanCost, wirePrefix, List.reverse_append, List.append_assoc,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem prefix_length_le (k : ℕ) (mask : List Bool) :
    (wirePrefix k mask).length ≤ 2 * mask.length * (k + mask.length + 1) := by
  induction mask generalizing k with
  | nil => simp [wirePrefix]
  | cons b bs ih =>
    have h := ih (k + 1)
    cases b <;> simp only [wirePrefix, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_append, record, Encoding.length_frame, unary_length] at h ⊢ <;> nlinarith

theorem encoding_length_le (mask : List Bool) :
    (ProgramEncoding.encodeRecords (records 0 mask)).length ≤
      2 * mask.length * (mask.length + 1) + 1 := by
  rw [← prefix_encoding, List.length_append]
  have h := prefix_length_le 0 mask
  simpa using Nat.add_le_add_right h 1

theorem scanCost_le (k : ℕ) (mask : List Bool) :
    scanCost k mask ≤ 10 * mask.length * (k + mask.length + 1) := by
  induction mask generalizing k with
  | nil => simp [scanCost]
  | cons b bs ih =>
    have h := ih (k + 1)
    cases b <;> simp only [scanCost, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] at h ⊢ <;> nlinarith

def final (mask : List Bool) : Cfg 4 4 23 :=
  ⟨none, regs false false,
    stackWords (ProgramEncoding.encodeRecords (records 0 mask)) (unary mask.length) [] []⟩

theorem finish_trace (k : ℕ) (word : List Bool) :
    Trace program (3 * word.length + 7)
      (cfg 18 false false [] (unary k) [] word.reverse)
      ⟨none, regs false false, stackWords (word ++ [false]) (unary k) [] []⟩ := by
  have hpush : Trace program 1 (cfg 18 false false [] (unary k) [] word.reverse)
      (cfg 19 false false [] (unary k) [] (false :: word.reverse)) := by
    apply Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords]
    funext i; fin_cases i <;> simp
  have ht := StackRoutines.transfer_trace program (3 : Fin 4) 0 (0 : Fin 4) 1
    19 20 21 22 (by decide) (by decide) rfl rfl rfl
    (regs false false) (stackWords [] (unary k) [] (false :: word.reverse))
  have htrans : Trace program (3 * word.length + 5)
      (cfg 19 false false [] (unary k) [] (false :: word.reverse))
      (cfg 22 false false (word ++ [false]) (unary k) [] []) := by
    have hend : StackRoutines.transferResult 22 3 0 0 1
        (regs false false) (stackWords [] (unary k) [] (false :: word.reverse)) =
        cfg 22 false false (word ++ [false]) (unary k) [] [] := by
      unfold StackRoutines.transferResult cfg
      congr 1
      · funext i; fin_cases i <;> simp [regs, readRegs]
      · funext i; fin_cases i <;> simp [StackRoutines.transferResult,
          StackRoutines.transferStacks, stackWords]
    rw [hend] at ht
    convert ht using 1 <;> first | omega | simp [cfg, stackWords, Nat.mul_add, Nat.add_assoc]
  have hh : Trace program 1 (cfg 22 false false (word ++ [false]) (unary k) [] [])
      ⟨none, regs false false, stackWords (word ++ [false]) (unary k) [] []⟩ := by
    exact .cons rfl (.refl _)
  convert hpush.trans (htrans.trans hh) using 1 <;> omega

/-- All four registers may initially be arbitrary. The two constants are
initialized by the program, and the first source read resets the other two. -/
theorem program_trace_regs (mask : List Bool) (r : Regs) :
    Trace program (scanCost 0 mask + 3 * (wirePrefix 0 mask).length + 11)
      ⟨some program.entry, r, stackWords mask [] [] []⟩ (final mask) := by
  have hinit : Trace program 2 ⟨some program.entry, r, stackWords mask [] [] []⟩
      (cfg 2 (r 0) (r 1) mask [] [] []) := by
    apply Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, execInstr, program, cfg, regs, stackWords]
    congr 2
    funext i; fin_cases i <;> simp
  have hscan : Trace program (scanCost 0 mask + 2)
      (cfg 2 (r 0) (r 1) mask [] [] [])
      (cfg 18 false false [] (unary mask.length) [] (wirePrefix 0 mask).reverse) := by
    simpa [unary] using scan_trace 0 mask (r 0) (r 1) []
  have hfinish := finish_trace mask.length (wirePrefix 0 mask)
  have h := hinit.trans (hscan.trans hfinish)
  convert h using 1 <;> first | omega | simp [final, unary, prefix_encoding]

/-- Full execution from the ordinary one-input-stack convention. The
position counter is created during the scan and retained at the end. -/
theorem program_trace (mask : List Bool) :
    Trace program (scanCost 0 mask + 3 * (wirePrefix 0 mask).length + 11)
      (initial program mask) (final mask) := by
  have hi : initial program mask =
      ⟨some program.entry, (fun _ => false), stackWords mask [] [] []⟩ := by
    unfold initial
    congr 1
    funext i; fin_cases i <;> simp [initial, program, stackWords]
  rw [hi]
  exact program_trace_regs mask (fun _ => false)

/-- The complete parsing, unary arithmetic, escaping, and reversal cost is
quadratic in the width of the supplied mask. -/
theorem program_runsIn (mask : List Bool) :
    RunsIn program (100 * (mask.length + 1) ^ 2) (initial program mask) (final mask) := by
  refine ⟨_, ?_, program_trace mask⟩
  have hp := prefix_length_le 0 mask
  have hc := scanCost_le 0 mask
  nlinarith

theorem primitive_runsIn (mask : List Bool) :
    Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (100 * (mask.length + 1) ^ 2))
      ((primitive program).init mask) (primitiveCfg program (final mask)) := by
  simpa only [primitive_initial] using primitive_execution program (program_runsIn mask)

theorem records_length_le (k : ℕ) (mask : List Bool) :
    (records k mask).length ≤ mask.length := by
  induction mask generalizing k with
  | nil => simp [records]
  | cons b bs ih => cases b <;> simp [records] <;> exact (ih (k + 1)).trans (by omega)

theorem record_bound (k : ℕ) (mask : List Bool) (word : List Bool)
    (hw : word ∈ records k mask) : word.length < k + mask.length := by
  induction mask generalizing k with
  | nil => simp [records] at hw
  | cons b bs ih =>
    cases b with
    | false =>
      have h := ih (k + 1) (by simpa [records] using hw)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    | true =>
      rcases List.mem_cons.mp (show word ∈ unary k :: records (k + 1) bs from hw) with h | h
      · subst word; simp
      · have h' := ih (k + 1) h
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

end Sudoku.GreedyIndexRecordsProgram
