import Rule30.QueueDialSieveCache

/-! Pulses on a single binary wire reproduce the complete trip
duration. Apart from keeping and testing that one bit, pass and
turn timing use only arrival events. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def align (f : Stream) (s q t : Nat) :=
  6*s+q≤t ∧ net f q t≠none ∧ ∀u,6*s+q≤u → u<t → net f q u=none

def back (f : Stream) (s : Nat) : Nat → Nat → Nat → Prop
  | 0,t,u => wait (net f 0) t 2 (6*u)
  | q+1,t,u =>
    ∃r,wait (net f q) (t+1) ((store f s q).toNat+1) r ∧ back f s q r u

def trip (f : Stream) (s q k u : Nat) :=
  ∃a t,align f s q a ∧ wait (net f q) a k t ∧ back f s q t u

theorem arrived (q t : Nat) : net feed q t=none ↔ layer root q t=none := by
  rw [chain,row,wire,gap]

theorem waited (q t k u : Nat) :
    wait (net feed q) t k u ↔ wait (layer root q) t k u := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [wait,wait]
    exact exists_congr fun r => and_congr (by simp only [Ripple.next,ne_eq,arrived]) (ih r)

theorem returned (s q t u : Nat) (p : 0<s) :
    back feed s q t u ↔ Ridge.back root s q t u := by
  induction q generalizing t with
  | zero => exact waited ..
  | succ q ih =>
    rw [back,Ridge.back,recorded _ _ p]
    exact exists_congr fun r => and_congr (waited ..) (ih r)

theorem sameTrip (s q k u : Nat) (p : 0<s) :
    trip feed s q k u ↔ Ridge.trip root s q k u := by
  simp only [trip,Ridge.trip,align,Ridge.align,waited,returned s q _ _ p,ne_eq,arrived]

theorem timed (s q k u : Nat) (p : 0<s) :
    trip feed s q k u ↔ u=s+2^q*(k+2) :=
  (sameTrip _ _ _ _ p).trans (Ridge.timed s q k u p)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
