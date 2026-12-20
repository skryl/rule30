import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderDifference

/-!
A finite interface for a register at an arbitrary ray address.
The next program need only be emitted on the two input rays.
The register may be moving into a region which had no previous
tape or workspace invariant.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Commands (Op)
open Carrier (ray)
set_option maxRecDepth 6000
set_option maxHeartbeats 2350000

def port (x : Row) (t : Nat) (j : Int) : Op := (ray x t (j-1),ray x t j)
def read4 (x : Row) (t : Nat) (j : Int) : Bits :=
  (ray x t (j+1),ray x t (j+2),ray x t (j+3),ray x t (j+4))
def read8 (x : Row) (t : Nat) (j : Int) : State :=
  (read4 x t j,read4 x t (j+4))

def Feed (x : Row) (t : Nat) (j : Int) : List Op → Prop
  | [] => True
  | q::l => port x t j=q ∧ Feed x (t+1) j l

structure Cursor (x : Row) (t : Nat) (j : Int) (l : List Op) (r : State) : Prop where
  input : Feed x t j l
  data : read8 x t j=r

def advance (r p : Op) : Op :=
  (localRule p.1 p.2 r.1,localRule p.2 r.1 r.2)

variable {x : Row} {t : Nat} {j : Int} {l w : List Op} {p : Op} {r : State} {f : Map} {b h : Bool}

theorem portStep (x : Row) (t : Nat) (j : Int) :
    port x (t+1) (j+2)=advance (port x t (j+2)) (port x t j) := by
  simp only [port,advance,Carrier.advance]
  rw [show j+2-1-2=j-1 by omega,show j+2-1-1=j by omega,show j+2-2=j by omega]

theorem readStep (x : Row) (t : Nat) (j : Int) :
    read4 x (t+1) j=step (read4 x t j) (port x t j) := by
  simp only [read4,step,port,Carrier.advance]
  rw [show j+1-2=j-1 by omega,show j+1-1=j by omega,show j+2-2=j by omega,
    show j+2-1=j+1 by omega,show j+3-2=j+1 by omega,show j+3-1=j+2 by omega,
    show j+4-2=j+2 by omega,show j+4-1=j+3 by omega]

theorem nextPair (x : Row) (t : Nat) (j : Int) : port x t (j+4)=pair (read4 x t j) := by
  rw [port,read4,pair,show j+4-1=j+3 by omega]

theorem step8 (x : Row) (t : Nat) (j : Int) :
    read8 x (t+1) j=tick (read8 x t j) (port x t j) := by
  rw [read8,readStep,readStep,nextPair]
  rfl

theorem Feed.drop (g : Feed x t j (l++w)) : Feed x (t+l.length) j w := by
  induction l generalizing t with
  | nil => exact g
  | cons q l ih =>
    rw [List.cons_append,Feed] at g
    rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega]
    exact ih g.2

theorem Feed.run (g : Feed x t j (l++w)) :
    read8 x (t+l.length) j=l.foldl tick (read8 x t j) := by
  induction l generalizing t with
  | nil => rfl
  | cons q l ih =>
    rw [List.cons_append,Feed] at g
    rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega,
      ih g.2,step8,g.1,List.foldl_cons]

theorem Cursor.run (g : Cursor x t j (l++w) r) :
    Cursor x (t+l.length) j w (l.foldl tick r) :=
  ⟨g.input.drop,by rw [g.input.run,g.data]⟩

theorem Cursor.exec (g : Cursor x t j (word f++w) (entry b h)) :
    Cursor x (t+6) j w (entry (atBit f b) (h || b)) := by
  have d := g.run
  rwa [(table f b h).1,(table f b h).2] at d

theorem Cursor.raw (g : Cursor x t j l (entry b h)) :
    ray x t (j+4)=b ∧ ray x t (j+8)=h := by
  have a := congrArg (fun r:State=>bit r.1) g.data
  have e := congrArg (fun r:State=>bit r.2) g.data
  rw [show j+8=j+4+4 by omega]
  exact ⟨a,e⟩

theorem Slot.cursor (g : Slot x t l r) : Cursor x t 0 l r := by
  have d : read8 x t 0=r := Prod.ext
    (Prod.ext g.west.a (Prod.ext g.west.b (Prod.ext g.west.d g.west.result)))
    (Prod.ext g.a (Prod.ext g.b (Prod.ext g.d g.result)))
  refine ⟨?_,d⟩
  induction l generalizing r t with
  | nil => trivial
  | cons q l ih =>
    rw [Feed]
    have y := Joint.next g
    rw [←Carrier.add] at y
    exact ⟨g.west.pair,ih y (by rw [step8,d,show port x t 0=q from g.west.pair])⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
