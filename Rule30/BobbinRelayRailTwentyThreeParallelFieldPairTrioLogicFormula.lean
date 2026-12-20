import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioPhysical

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Signed literals name arbitrary input keys. A true outer connective
means CNF, false means DNF. In either case one counter suffices,
counting false clauses or true terms, respectively.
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

structure Lit (α : Type) where
  key : α
  neg : Bool
  deriving Repr, DecidableEq

abbrev Clause (α : Type) := List (Lit α)
abbrev Formula (α : Type) := List (Clause α)

def Lit.eval (a : α → Bool) (l : Lit α) := a l.key ^^ l.neg

def cnf (f : Formula α) (a : α → Bool) := f.all fun c => c.any (Lit.eval a)
def dnf (f : Formula α) (a : α → Bool) := f.any fun c => c.all (Lit.eval a)

def eval (outer : Bool) (f : Formula α) (a : α → Bool) :=
  if outer then cnf f a else dnf f a
def size (f : Formula α) := f.length+f.flatten.length

def test (outer : Bool) (a : α → Bool) (c : Clause α) :=
  c.all fun l => l.eval a ^^ outer

def tally (outer : Bool) (a : α → Bool) : Formula α → Nat
  | [] => 0
  | c::f => (test outer a c).toNat+tally outer a f

theorem negative (a : α → Bool) (c : Clause α) :
    test true a c=(!(c.any (Lit.eval a))) := by
  induction c <;> simp_all [test]

theorem meaning (outer : Bool) (f : Formula α) (a : α → Bool) :
    (outer ^^ decide (0<tally outer a f))=eval outer f a := by
  induction f with
  | nil => cases outer <;> rfl
  | cons c f ih =>
    have e : decide (0<tally outer a (c::f))=(test outer a c || decide (0<tally outer a f)) := by
      rw [tally]
      cases test outer a c <;> simp <;> omega
    rw [e]
    cases outer with
    | true =>
      rw [negative]
      simp only [eval,cnf,Bool.true_xor,if_true,List.all_cons] at ih ⊢
      rw [Bool.not_or,Bool.not_not,ih]
    | false =>
      simp only [eval,dnf,Bool.false_xor,if_false,List.any_cons] at ih ⊢
      rw [ih]
      simp [test]

theorem bound (outer : Bool) (f : Formula α) (a : α → Bool) :
    tally outer a f≤f.length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c f ih =>
    rw [List.length_cons,tally]
    cases test outer a c <;> simp <;> omega

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
