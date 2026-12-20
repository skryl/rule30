import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveCycleRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The three primitive records share the same input and output code. Site displacement, time and the complete prepared suffix are independent of the current label.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

inductive Op
  | s | c | m
  deriving DecidableEq, Repr

def Op.update : Op → Map
  | .s => swap
  | .c => cycle
  | .m => merge

def Op.delay : Op → Nat
  | .s => 53
  | .c => 432
  | .m => 83

def Op.width : Op → Nat
  | .s => 80
  | .c => 660
  | .m => 122

def Op.load : Op → Tape → Tape
  | .s => Swap.load
  | .c => Cycle.load
  | .m => Offset.Positive.load

theorem Op.run (a : Op) (hn : 2≤n) (h : State x n j) (d : drop x n=a.load s) :
    State (steps x a.delay) (n+a.width) (a.update j) ∧
    drop (steps x a.delay) (n+a.width)=s := by
  cases a
  · exact Swap.run hn h d
  · exact Cycle.run hn h d
  · exact erase hn h d

def apply : List Op → Map
  | [],j => j
  | a::w,j => apply w (a.update j)

def stock : List Op → Tape → Tape
  | [],s => s
  | a::w,s => a.load (stock w s)

def time : List Op → Nat
  | [] => 0
  | a::w => a.delay+time w

def rays : List Op → Nat
  | [] => 0
  | a::w => a.width+rays w

theorem append (u v : List Op) (j : Digit) :
    apply (u++v) j=apply v (apply u j) := by
  induction u generalizing j with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,apply,apply,ih]

theorem run (w : List Op) (hn : 2≤n) (h : State x n j) (d : drop x n=stock w s) :
    State (steps x (time w)) (n+rays w) (apply w j) ∧ drop (steps x (time w)) (n+rays w)=s := by
  induction w generalizing n j x with
  | nil => exact ⟨h,d⟩
  | cons a w ih =>
    rw [stock] at d
    obtain ⟨v,e⟩ := a.run hn h d
    rw [time,steps_add,rays,←Nat.add_assoc,apply]
    exact ih (by omega) v e

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
