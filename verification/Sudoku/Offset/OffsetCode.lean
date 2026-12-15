import Sudoku.Digits.Compiler.Compile

/-! Fixed finite code over bit strings. The trace includes the time for copying
the state and for clearing the old stack on every iteration. -/
namespace Sudoku.Frontier.Offset
open DigitWireLang OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

abbrev Bits := List Bool

inductive Code where
  | atom (e : Expr 1)
  | comp (f g : Code)
  | cat (f g : Code)
  | test (t f g : Code)
  | loop (f : Code)

inductive Run : Code → Bits → Bits → ℕ → Prop where
  | atom (e : Expr 1) (x : Bits) :
    Run (.atom e) x (e.eval (fun _ => x)) (e.budget x.length)
  | comp {x y z : Bits} {f g : Code} {a b : ℕ} :
    Run f x y a → Run g y z b → Run (.comp f g) x z (a + b + 2*y.length + 3)
  | cat {x y z : Bits} {f g : Code} {a b : ℕ} :
    Run f x y a → Run g x z b → Run (.cat f g) x (y ++ z) (a+b)
  | test {x w z : Bits} {t f g : Code} {a b : ℕ} :
    Run t x w a → Run (if w.headD false then f else g) x z b →
    Run (.test t f g) x z (a+b+2*w.length+10)
  | done {x : Bits} (f : Code) :
    Run (.loop f) (false :: x) x (100*(x.length+2))
  | more {x y z : Bits} {f : Code} {a b : ℕ} :
    Run f x y a → Run (.loop f) y z b →
    Run (.loop f) (true :: x) z (a+b+100*(x.length+y.length+2))

structure Compiled (p : Code) where
  slots : ℕ
  command : ∀ {S}, Layout 1 slots S → Cmd 2 S
  correct : ∀ {S} (l : Layout 1 slots S) (d : State 2 S) {x y n},
    Run p x y n → d.stacks (l.inputs 0) = x →
    (∀ i, d.stacks (l.work i) = []) →
    ∃ t f, Eval (command l) t d f ∧
      f.stacks = Function.update d.stacks l.dst (y ++ d.stacks l.dst) ∧ t ≤ n

end Sudoku.Frontier.Offset
