import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicPins

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Unbounded fan-in depth three, with independent gates at the literal, term and group levels.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Deep

abbrev Circuit (α : Type) := List (Formula α)

def eval (outer : Bool) (f : Circuit α) (a : α → Bool) :=
  if outer then f.all (fun g => dnf g a) else f.any (fun g => cnf g a)

def found (outer : Bool) (a : α → Bool) (g : Formula α) :=
  g.any (test (!outer) a)

def failures (outer : Bool) (a : α → Bool) : Circuit α → Nat
  | [] => 0
  | g::f => (!found outer a g).toNat+failures outer a f

theorem failed (a : α → Bool) (g : Formula α) :
    found false a g=(!cnf g a) := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    simp only [found,Bool.not_false,List.any_cons,cnf,List.all_cons,negative,Bool.not_and] at *
    rw [ih]

theorem meaning (outer : Bool) (f : Circuit α) (a : α → Bool) :
    (outer ^^ decide (0<failures outer a f))=eval outer f a := by
  induction f with
  | nil => cases outer <;> rfl
  | cons g f ih =>
    have e : decide (0<failures outer a (g::f))=
        ((!found outer a g) || decide (0<failures outer a f)) := by
      rw [failures]
      cases found outer a g <;> simp <;> omega
    rw [e]
    cases outer with
    | true =>
      simp only [eval,Bool.true_xor,if_true,List.all_cons] at ih ⊢
      rw [Bool.not_or,Bool.not_not,ih]
      have u : test false a=(fun c => c.all (Lit.eval a)) := by
        funext c; simp [test]
      simp [found,u,dnf]
    | false =>
      rw [failed]
      simp only [eval,Bool.false_xor,if_false,List.any_cons,Bool.not_not] at ih ⊢
      rw [ih]
      simp

inductive Flag where
  | done
  | bad
  | live
  deriving Repr

def mark : Flag → Trace
  | .done => digits "20020201222"
  | .bad => digits "200212200020"
  | .live => digits "202121212"

def ready (hit : Bool) : Flag := if hit then .done else .live
def waitFor (hit clean : Bool) : Flag :=
  if hit then .done else if clean then .live else .bad

def step (value : Bool) : Flag → Flag
  | .live => if value then .live else .bad
  | p => p

def finish : Flag → Flag
  | .bad => .live
  | _ => .done

theorem next (hit clean value : Bool) :
    step value (waitFor hit clean)=waitFor hit (clean && value) := by
  cases hit <;> cases clean <;> cases value <;> rfl

theorem boundary (hit clean : Bool) :
    finish (waitFor hit clean)=ready (hit || clean) := by
  cases hit <;> cases clean <;> rfl

end Deep

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
