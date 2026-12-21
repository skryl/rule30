import Rule30.ComplexityJoin
import Rule30.ComplexityPositive

/-!
A selected transformation may have any rank on each branch. Implement
the two maps separately, doing nothing on the other assignment. A
physical choice always uses an unsigned copy of the original bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
namespace SelectMap
open Rule30.Complexity.Positive (Pin)
open Five (Digit Map)
variable {α : Type}

inductive Kind where
  | perm | low | high
  deriving Repr, DecidableEq

def Kind.step : Kind → Bool → Map
  | .perm => Finger.update
  | .low => JoinLow.update
  | .high => JoinHigh.update

abbrev Slot (α : Type) := Kind × Pin α
abbrev Script (α : Type) := List (Slot α)

def execute (v : α → Bool) : Script α → Map
  | [], i => i
  | (c,p)::rest, i => execute v rest (c.step (Rule30.Complexity.Positive.load v p) i)

theorem append (v : α → Bool) (u w : Script α) (i : Digit) :
    execute v (u++w) i=execute v w (execute v u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons c u ih => cases c; exact ih _

inductive Letter where
  | z | o | x | l | h
  deriving Repr, DecidableEq

def place (p : Pin α) : Letter → Slot α
  | .z => (.perm, .z)
  | .o => (.perm, .o)
  | .x => (.perm, p)
  | .l => (.low, p)
  | .h => (.high, p)

def step : Letter → Bool → Map
  | .z, _ => Finger.update false
  | .o, _ => Finger.update true
  | .x, b => Finger.update b
  | .l, b => JoinLow.update b
  | .h, b => JoinHigh.update b

def eval (b : Bool) : List Letter → Map
  | [], i => i
  | a :: w, i => eval b w (step a b i)

theorem installed (v : α → Bool) (p : Pin α) (w : List Letter) (i : Digit) :
    execute v (w.map (place p)) i = eval (Rule30.Complexity.Positive.load v p) w i := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih => cases c <;> exact ih _

open Letter

def code : Bool → Five.Op → List Letter
  | false, .s => [o,z,x,o,o,z,o,o]
  | false, .c => [z,z,o,x,o,z,o,x,z,x,x,x]
  | false, .m => [z,z,o,x,o,x,l,z,o,x,x]
  | true, .s => [z,z,x,z,z]
  | true, .c => [x,x,z,x,z]
  | true, .m => [z,z,o,h,z,z,z,o,h,z]

theorem conditional (side b : Bool) (a : Five.Op) (i : Digit) :
    eval b (code side a) i=(if b=side then a.update i else i) := by
  cases a <;> decide +revert +kernel

theorem controls (b side : Bool) (w : List Five.Op) (i : Digit) :
    eval b (w.flatMap (code side)) i=(if b=side then Five.apply w i else i) := by
  have e : ∀ u v : List Letter, ∀j, eval b (u++v) j=eval b v (eval b u j) := by
    intro u v j
    induction u generalizing j with
    | nil => rfl
    | cons a u ih => exact ih _
  induction w generalizing i with
  | nil => simp [eval,Five.apply]
  | cons a w ih =>
    rw [List.flatMap_cons,e,conditional,ih,Five.apply]
    split <;> rfl

def compile (p : Pin α) (f g : Map) : Script α :=
  ((Five.complete f).flatMap (code false)).map (place p) ++
  ((Five.complete g).flatMap (code true)).map (place p)

theorem any_pair (v : α → Bool) (p : Pin α) (f g : Map) (i : Digit) :
    execute v (compile p f g) i=(if Rule30.Complexity.Positive.load v p then g i else f i) := by
  rw [compile,append,installed,installed,controls,controls,Five.correct,Five.correct]
  cases Rule30.Complexity.Positive.load v p <;> rfl

structure Branch (α : Type) where
  source : Pin α
  low : Map
  high : Map

def run (v : α → Bool) : List (Branch α) → Map
  | [], i => i
  | a :: w, i => run v w (if Rule30.Complexity.Positive.load v a.source then a.high i else a.low i)

def program (w : List (Branch α)) : Script α :=
  w.flatMap (fun a => compile a.source a.low a.high)

theorem computes (v : α → Bool) (w : List (Branch α)) (i : Digit) :
    execute v (program w) i = run v w i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [program,List.flatMap_cons,←program,append,any_pair,ih,run]

end SelectMap
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
