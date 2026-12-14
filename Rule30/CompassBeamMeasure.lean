import Rule30.CompassBeamWrite

/-!
At an alignment, both physical edges lie in a finite interval
determined by the measured address. The observer can read the
span there by two finite first-hit searches.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Beam
open HeadPilot (live)
open Center (Edge)
open Ring (scale row launch)
open Pulse (Word)

def radius (k : Nat) := 64*(scale k*208)+8

def left (B : Nat) (x : Row) :=
  Odometer.first (fun i => x (↑i-B)) (2*B)

def right (B : Nat) (x : Row) :=
  Odometer.first (fun i => trigger x (↑B-i)) (2*B)

def span (B : Nat) (x : Row) := 2*B-left B x-right B x-8

theorem measured {x : Row} {B : Nat} {l r : Int}
    (a : Edge x l) (b : Front x r) (u : -(B:Int)≤l) (v : r≤B) (w : l≤r) :
    span B x=(r-l-8).toNat := by
  have p : left B x=(l+B).toNat := by
    apply Tally.found (by omega)
    · rw [show (↑(l+B).toNat:Int)-B=l by omega]
      exact a.1
    intro i hi
    exact a.2 _ (by omega)
  have g : right B x=((B:Int)-r).toNat := by
    apply Tally.found (by omega)
    · rw [show (B:Int)-↑((B:Int)-r).toNat=r by omega]
      have e : x r≠x (r+143) := b.1
      rw [trigger,Bool.eq_not_of_ne e]
      simp
    intro i hi
    have e := b.2 ((B:Int)-i) (by omega)
    rw [copy] at e
    rw [trigger,e,Bool.xor_self]
  rw [span,p,g];omega

theorem size {s a k : Nat} (g : s+a≤scale k*208) :
    span (radius k) (run (live s) (32*a))=64*(s+a) := by
  rw [measured ((edge s).after _) (moves (present s) _) (by unfold radius;omega)
    (by unfold radius;omega) (by omega)]
  omega

theorem freshSize (j : Nat) : launch j []+0≤scale j*208 := by
  rw [Ring.tip];omega

end Rule30.Rotor.Front.Pair.Compass.Beam
