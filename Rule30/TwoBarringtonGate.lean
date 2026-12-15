import Rule30.TwoBarringtonRank
import Rule30.TwoFeedbackFive

/-!
A closed set of six five-cycles for the short packet clock. Each is
a commutator of two others. False paths are the identity on *all*
five states, so conjunction needs no reset, nor any conjugating gates.
-/
namespace Rule30.Two.Barrington
open Feedback.Five (State eval compose)

inductive Cycle | a | ai | b | bi | c | ci
  deriving DecidableEq, Repr

namespace Cycle

def rev : Cycle → Cycle
  | a => ai | ai => a | b => bi | bi => b | c => ci | ci => c

def turn (q : Cycle) (s : State) : State := match q with
  | a => [1,2,3,4,0][s.val]!
  | ai => [4,0,1,2,3][s.val]!
  | b => [2,4,1,0,3][s.val]!
  | bi => [3,2,0,4,1][s.val]!
  | c => [3,2,4,1,0][s.val]!
  | ci => [4,3,1,0,2][s.val]!

def pair : Cycle → Cycle × Cycle
  | a => (ci,bi) | ai => (bi,ci)
  | b => (c,ai) | bi => (ai,c)
  | c => (b,a) | ci => (a,b)

def effect (q : Cycle) (v : Bool) (s : State) : State := if v then q.turn s else s

theorem inverse (q : Cycle) (s : State) : q.rev.turn (q.turn s)=s ∧ q.turn (q.rev.turn s)=s := by
  cases q <;> decide +revert +kernel

theorem commutator (q : Cycle) (x y : Bool) (s : State) :
    let u := q.pair.1
    let v := q.pair.2
    v.rev.effect y (u.rev.effect x (v.effect y (u.effect x s)))=q.effect (x && y) s := by
  cases q <;> decide +revert +kernel

theorem invert (q : Cycle) (b : Bool) (s : State) :
    q.turn (q.rev.effect b s)=q.effect (!b) s := by
  cases b
  · rfl
  exact (inverse q s).2

end Cycle

inductive Pin (α : Type)
  | low | high | ask (x : α)
  deriving Repr, DecidableEq

open Pin
variable {α : Type}
abbrev Script (α : Type) := List (Pin α)

def read (v : α → Bool) : Pin α → Bool
  | low => false
  | high => true
  | ask x => v x

def runPins (v : α → Bool) (p : Script α) := eval (p.map (read v))

theorem join (v : α → Bool) (u w : Script α) (s : State) :
    runPins v (u++w) s=runPins v w (runPins v u s) := by
  rw [runPins,List.map_append,compose];rfl

def fixed : Cycle → Script α
  | .a => [low,low]
  | .ai => [low,low,low]
  | .b => [low,low,high,low,high]
  | .bi => [low,high,low,high,low,low,low,low]
  | .c => [high,low,high]
  | .ci => [low,high,low,high,low]

def test (x : α) : Cycle → Bool → Script α
  | .a,false => [low,low,low,ask x,low,ask x,low,ask x,low,ask x]
  | .a,true => [ask x,ask x]
  | .ai,false => [low,low,low,ask x,ask x]
  | .ai,true => [low,ask x,low,ask x,low,ask x,low,ask x]
  | .b,false => [low,low,ask x,low,ask x]
  | .b,true => [low,ask x,low,ask x,low,ask x,low,high,ask x,high]
  | .bi,false => [low,ask x,low,ask x,low,low,low,low,ask x,ask x]
  | .bi,true => [low,high,low,high,low,ask x,low,ask x]
  | .c,false => [ask x,low,ask x,ask x,ask x]
  | .c,true => [low,ask x,low,ask x,low,high,low,high]
  | .ci,false => [low,ask x,low,ask x,low]
  | .ci,true => [high,ask x,ask x,ask x,ask x,high]

theorem fixed_ok (v : α → Bool) (q : Cycle) (s : State) :
    runPins v (fixed q) s=q.turn s := by
  cases q <;> simp only [runPins,fixed,List.map_cons,List.map_nil,read] <;> decide +revert +kernel

theorem test_ok (v : α → Bool) (x : α) (q : Cycle) (n : Bool) (s : State) :
    runPins v (test x q n) s=q.effect (v x ^^ n) s := by
  cases q <;> cases n <;> simp only [runPins,test,List.map_cons,List.map_nil,read] <;>
    cases v x <;> decide +revert +kernel

theorem fixed_cost (q : Cycle) : (fixed (α:=α) q).length≤8 := by
  cases q <;> simp [fixed]

theorem test_cost (q : Cycle) (n : Bool) (x : α) : (test x q n).length≤10 := by
  cases q <;> cases n <;> simp [test]

end Rule30.Two.Barrington
