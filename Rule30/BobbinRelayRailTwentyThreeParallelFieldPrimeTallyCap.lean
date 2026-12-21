import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTallyOrbit
import Rule30.BobbinLogicTailPrimeRotorCap

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Turn an arbitrary weighted threshold into a cutoff time for a stationary
receiver. The added true term handles thresholds above the entire capacity.
One neutral field of bounded size aligns the last accepted score.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

namespace Quota
open Rotor
open Rotor.Cap (drive detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

def reverseTerms (u : Program α) : Program α :=
  u.map fun t => (.neg t.1,t.2)
def complement (u : Program α) : Program α :=
  (.neg .zero,1)::reverseTerms u
def expand (u : Program α) : Program α :=
  u.map fun t => (t.1,5*t.2)
def weight (u : Program α) := code (expand (complement u))
def value (a : α → Bool) (u : Program α) := total a (complement u)
def limit (u : Program α) (m : Nat) := capacity u+1-m

private theorem sum (a : α → Bool) (u : Program α) :
    total a (reverseTerms u)+total a u=capacity u := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    change score a (.neg t.1,t.2)+total a (reverseTerms u)+(score a t+total a u)=t.2+capacity u
    simp only [score,Formula.eval]
    cases t.1.eval a <;> simp <;> omega

theorem value_eq (a : α → Bool) (u : Program α) :
    value a u+total a u=capacity u+1 ∧ 1≤value a u := by
  have g := sum a u
  change 1+total a (reverseTerms u)+total a u=capacity u+1 ∧ 1≤1+total a (reverseTerms u)
  omega

theorem scales (a : α → Bool) (u : Program α) :
    total a (expand u)=5*total a u := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    change score a (t.1,5*t.2)+total a (expand u)=5*(score a t+total a u)
    simp only [score]
    split <;> omega

theorem limit_ok (a : α → Bool) (u : Program α) (m : Nat) :
    value a u≤limit u m ↔ m≤total a u := by
  have h := value_eq a u
  unfold limit
  omega

def base (u : Program α) := 16+fee (weight u)
def pad (u : Program α) (m : Nat) :=
  20+(13*(base u+5*limit u m))%20
def epochs (u : Program α) (m : Nat) :=
  (base u+5*limit u m+3*pad u m-40)/20
def index (a : α → Bool) (u : Program α) (m : Nat) :=
  (base u+5*value a u+3*pad u m)/5
def cap (u : Program α) (m : Nat) := 4*epochs u m+8+capacity u+1

theorem charge (u : Program α) (m : Nat) :
    base u+5*limit u m+3*pad u m=20*epochs u m+40 := by
  unfold epochs pad
  omega

theorem exactIndex (a : α → Bool) (u : Program α) (m : Nat) :
    base u+5*value a u+3*pad u m=5*index a u m ∧
      index a u m+limit u m=4*epochs u m+8+value a u := by
  have h := charge u m
  unfold index
  omega

theorem early (a : α → Bool) (u : Program α) (m : Nat) :
    index a u m≤4*epochs u m+8 ↔ m≤total a u := by
  have h := exactIndex a u m
  rw [←limit_ok]
  omega

theorem included (a : α → Bool) (u : Program α) (m : Nat) :
    index a u m≤cap u m := by
  have h := exactIndex a u m
  have g := value_eq a u
  unfold cap
  omega

end Quota

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
