import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderTwinCause

/-!
A pair of four-cell registers sharing a clock. Each instruction
applies any unary Boolean operation on the first while OR-ing
the current raw bit into the second. The second flag remains
available throughout the instructions.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 5700
set_option maxHeartbeats 2200000

abbrev State := Bits × Bits
abbrev Map := Bool × Bool
def pair (r : Bits) : Op := (r.2.2.1,r.2.2.2)
def tick (r : State) (p : Op) := (step r.1 p,step r.2 (pair r.1))
def entry (b h : Bool) : State := (acc b,true,!b,false,h)
def atBit (f : Map) (b : Bool) := if b then f.2 else f.1
def word (f : Map) := Register.pulses (match f.1,f.2 with
  | false,false => "310030"
  | true,false  => "000230"
  | false,true  => "000000"
  | true,true   => "310300")

theorem table (f : Map) (b h : Bool) :
    (word f).length=6 ∧ (word f).foldl tick (entry b h)=entry (atBit f b) (h || b) := by
  obtain ⟨a,d⟩ := f
  revert a d b h
  decide +kernel

structure Joint (x : Row) (w : List Op) (r : State) : Prop where
  west : Ready x w r.1
  a : x 5=r.2.1
  b : x 6=r.2.2.1
  d : x 7=r.2.2.2.1
  result : x 8=bit r.2

def Slot (x : Row) (t : Nat) (w : List Op) (r : State) := Joint (ray x t) w r
def flag (x : Row) (t : Nat) := ray x t 8

variable {x : Row} {w l : List Op} {t : Nat} {r : State} {q : Op} {b h : Bool} {f : Map}

theorem Joint.next (g : Joint x (q::w) r) : Joint (ray x 1) w (tick r q) := by
  have z (i : Int) : ray x 1 i=localRule (x (i-2)) (x (i-1)) (x i) := by
    rw [Carrier.advance];simp [ray,Rule30.run]
  have out {a b c d e f : Bool} (i : a=d) (j : b=e) (k : c=f) :
      localRule a b c=localRule d e f := by rw [i,j,k]
  exact ⟨g.west.next,(z _).trans (out g.west.d g.west.result g.a),
    (z _).trans (out g.west.result g.a g.b),(z _).trans (out g.a g.b g.d),
    (z _).trans (out g.b g.d g.result)⟩

theorem Joint.run (g : Joint x (l++w) r) :
    Joint (ray x l.length) w (l.foldl tick r) := by
  induction l generalizing x r with
  | nil => rwa [List.length_nil,List.foldl_nil,show ray x 0=x by funext i;simp [ray,Rule30.run]]
  | cons q l ih =>
    rw [List.length_cons,List.foldl_cons,show l.length+1=1+l.length by omega,Carrier.add]
    exact ih g.next

theorem Slot.exec (g : Slot x t (word f++w) (entry b h)) :
    Slot x (t+6) w (entry (atBit f b) (h || b)) := by
  have p := g.run
  rwa [(table f b h).1,(table f b h).2,←Carrier.add] at p

theorem Slot.raw (g : Slot x t w (entry b h)) : result x t=b ∧ flag x t=h :=
  ⟨g.west.result,g.result⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
