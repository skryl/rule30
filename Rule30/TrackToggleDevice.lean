import Rule30.TrackTogglePort

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

/-- The stationary port is tagged from 001. A single boot pulse comes
from the first low at the opposite 100. No coordinates are supplied. -/
structure Device where
  core : Site
  outlet : Bool
  armed : Bool
  pulse : Bool
  deriving DecidableEq, Repr

def startDevice (l c r : Bool) : Device :=
  ⟨install l c r,false,l && !c && !r,false⟩

def tick (l c r : Device) : Device :=
  ⟨rule l.core c.core r.core,
    if c.core.warm then c.outlet else l.core.aux.lamp,
    if c.core.warm then c.armed && c.core.rawBit else r.armed,
    c.core.warm && ((c.armed && !c.core.rawBit) || r.pulse)⟩

def evolve (x : Row) : Nat → Int → Device
  | 0,i => startDevice (x (i-1)) (x i) (x (i+1))
  | t+1,i => tick (evolve x t (i-1)) (evolve x t i) (evolve x t (i+1))

theorem core (x : Row) (t : Nat) (i : Int) : (evolve x t i).core=evolution x t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [evolve,tick,evolution,ih]

theorem rawProjection (x : Row) (t : Nat) (i : Int) :
    (evolve x t i).core.rawBit=run x t i := by rw [core,rawRun]

def node (u : Word) := evolve (input u)

theorem nodeNext (u : Word) (t : Nat) (i : Int) :
    node u (t+1) i=tick (node u t (i-1)) (node u t i) (node u t (i+1)) := rfl

theorem warm (u : Word) (t : Nat) (i : Int) : (node u (t+1) i).core.warm=true := rfl

theorem single (u : Word) (i : Int) :
    input u i=true ∧ input u (i+1)=false ∧ input u (i+2)=false ↔ i=0 := by
  simp only [input,decide_eq_true_eq,decide_eq_false_iff_not];omega

theorem portAt (u : Word) (t : Nat) (i : Int) :
    (node u (t+1) i).outlet=true ↔ i=edge u := by
  induction t with
  | zero =>
    change (evolution (input u) 1 i).aux.lamp=true ↔ i=edge u
    rw [delayed]
    exact (light u 0 i).trans (by omega)
  | succ t ih => exact ih

theorem data (u : Word) (t : Nat) :
    (node u t (edge u)).core.aux.left=port u t := by rw [node,core,port]

end Rule30.TrackToggle
