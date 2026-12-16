import Rule30.TrackToggleVisit

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

/-- State recorded after a simultaneous read. A scan travels west.
Each pair of moving bits travels east. -/
inductive Flight
  | void
  | scan
  | send (b : Bool)
  deriving DecidableEq, Repr

structure Cell where
  lamp : Bool
  left : Flight
  near : Bool
  far : Bool
  deriving DecidableEq, Repr

/-- Both raw signals and both auxiliary neighbors are at distance at
most one from the updated site. The lamp starts a scan locally. -/
def update (w e : Cell) (self east : Bool) : Cell :=
  let p := if w.lamp then Flight.scan else e.left
  if p=.scan then
    if !w.lamp && !east then ⟨w.lamp,.send w.near,!w.near,w.far⟩
    else if !self then ⟨w.lamp,.send w.far,w.near,!w.far⟩
    else ⟨w.lamp,.scan,w.near,w.far⟩
  else ⟨w.lamp,p,w.near,w.far⟩

/-- Initialization tests one fixed three-bit word. Every later row
uses just the previous auxiliary row and the new raw row. -/
def sender (x : Row) : Nat → Int → Cell
  | 0,i => ⟨!x (i-2) && !x (i-1) && x i,.void,false,false⟩
  | t+1,i => update (sender x t (i-1)) (sender x t (i+1))
      (run x (t+1) i) (run x (t+1) (i+1))

theorem lit (w e : Cell) (b c : Bool) : (update w e b c).lamp=w.lamp := by
  unfold update;dsimp only;repeat' split <;> try rfl

theorem dark {w e : Cell} (b c : Bool) (f : w.lamp=false) (g : e.left=.void) :
    update w e b c=⟨false,.void,w.near,w.far⟩ := by
  simp [update,f,g]

def read (u : Word) := sender (input u)

theorem light (u : Word) (t : Nat) (i : Int) :
    (read u t i).lamp=true ↔ i=edge u+↑t := by
  induction t generalizing i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,←TrackStripe.locate]
    simp [read,sender,Marker,and_assoc]
  | succ t ih =>
    rw [read,sender,lit]
    exact (ih (i-1)).trans (by omega)

theorem darkAt (u : Word) (t : Nat) (i : Int) (l : i≠edge u+↑t) :
    (read u t i).lamp=false :=
  Bool.eq_false_iff.mpr (fun x => l ((light u t i).mp x))

end Rule30.TrackToggle
