import Sudoku.Offset.SimplexModBits
import Sudoku.Offset.SimplexModReduce

/-! Transport of a straight-line arithmetic program. Initial registers
hold the supplied constants and inputs. Later gates may reuse any
register including their destination. -/
namespace Sudoku.Frontier.SimplexModProgram
open SimplexModReduce SimplexModBits
variable {K L : Type*} [CommRing K] [CommRing L] {n B m : ℕ}

inductive Op
  | add | sub | mul

structure Gate (n : ℕ) where
  out : Fin n
  lhs : Fin n
  rhs : Fin n
  op : Op

def applyOp (op : Op) (x y : K) : K :=
  match op with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y

def tick (g : Gate n) (v : Fin n → K) :=
  Function.update v g.out (applyOp g.op (v g.lhs) (v g.rhs))

def eval : List (Gate n) → (Fin n → K) → (Fin n → K)
  | [], v => v
  | g :: gs, v => eval gs (tick g v)

theorem tick_map (φ : K →+* L) (g : Gate n) (v : Fin n → K) :
    tick g (fun i => φ (v i)) = (fun i => φ (tick g v i)) := by
  funext i
  by_cases e : i = g.out
  · subst i
    cases h : g.op <;> simp [tick, h, applyOp]
  · simp [tick,e]

theorem eval_map (φ : K →+* L) (code : List (Gate n)) (inputs : Fin n → K) :
    eval code (fun i => φ (inputs i)) = (fun i => φ (eval code inputs i)) := by
  induction code generalizing inputs with
  | nil => rfl
  | cons g gs ih =>
    simp only [eval,tick_map,ih]

/-- The bit-width charge covers two additions or subtractions and
one comparison even in the case that reduction is needed. -/
def operate (B : ℕ) (op : Op) (x y : Fin m) : Fin m × ℕ :=
  match op with
  | .add => (plus x y, 3*(B+1))
  | .sub => (minus x y, 3*(B+1))
  | .mul => times B x y

theorem operate_spec (hm : m < 2^B) (op : Op) (x y : Fin m) :
    value (operate B op x y).1 = applyOp op (value x) (value y) ∧
    (operate B op x y).2 ≤ 8*(B+1)^2 := by
  cases op with
  | add => exact ⟨value_plus _ _, by simp [operate]; nlinarith⟩
  | sub => exact ⟨value_minus _ _, by simp [operate]; nlinarith⟩
  | mul => exact times_eq hm x y

def run (B : ℕ) : List (Gate n) → (Fin n → Fin m) → (Fin n → Fin m) × ℕ
  | [], v => (v,0)
  | g :: gs, v =>
      let q := operate B g.op (v g.lhs) (v g.rhs)
      let r := run B gs (Function.update v g.out q.1)
      (r.1, q.2 + r.2)

theorem run_spec (hm : m < 2^B) (code : List (Gate n)) (v : Fin n → Fin m) :
    (∀ j, value ((run B code v).1 j) = eval code (fun i => value (v i)) j) ∧
    (run B code v).2 ≤ code.length * (8*(B+1)^2) := by
  induction code generalizing v with
  | nil => simp [run,eval]
  | cons g gs ih =>
    let q := operate B g.op (v g.lhs) (v g.rhs)
    let v' := Function.update v g.out q.1
    obtain ⟨eq,cost⟩ := operate_spec hm g.op (v g.lhs) (v g.rhs)
    have e : (fun i => value (v' i)) = tick g (fun i => value (v i)) := by
      funext i
      by_cases h : i = g.out
      · subst i
        simpa only [tick,v',q,Function.update_self] using eq
      · simp [tick,v',h]
    have step := ih v'
    rw [e] at step
    constructor
    · exact step.1
    · rw [List.length_cons,Nat.succ_mul gs.length,Nat.add_comm]
      exact Nat.add_le_add cost step.2

theorem run_count (hm : m < 2^B) (code : List (Gate n)) (inputs : Fin n → domain m)
    (v : Fin n → Fin m) (hv : ∀ j, value (v j) = reduce m (inputs j))
    (j : Fin n) (a : ℕ) (ha : a < m)
    (he : eval code (fun i => (inputs i).val) j = (a:ℚ)) :
    ((run B code v).1 j).val = a ∧ (run B code v).2 ≤ code.length * (8*(B+1)^2) := by
  have idR : eval code inputs j = (a : domain m) := by
    apply Subtype.ext
    have q := congrFun (eval_map (domain m).subtype code inputs) j
    exact q.symm.trans he
  obtain ⟨eq,cost⟩ := run_spec hm code v
  refine ⟨?_,cost⟩
  have z := eq j
  simp only [hv,eval_map,idR,map_natCast] at z
  have hval := congrArg ZMod.val z
  unfold value at hval
  rwa [ZMod.val_natCast_of_lt (Fin.isLt _), ZMod.val_natCast_of_lt ha] at hval

end Sudoku.Frontier.SimplexModProgram
