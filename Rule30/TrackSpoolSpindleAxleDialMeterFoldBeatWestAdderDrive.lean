import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderRays

/-!
Drive a future pulse program through a four-ray and a two-ray
relay. The pulse compiler needs a bounded lookahead. Everything
here concerns the same unmodified Rule 30 orbit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Commands (Op)
open Carrier (ray)
set_option maxRecDepth 5700
set_option maxHeartbeats 2050000

def controller (p q : Op) : Op := ((edge p q).1,(edge p q).2.1)
def back (p : Op) : List Op → List Op
  | [] => [zero]
  | q::l => controller p q::back q l

def rail := Register.pulses "003033023"
def adapt (l : List Op) := drive (rail ++ back zero l)

variable {x : Row} {t : Nat} {j : Int} {l : List Op} {p : Op}

theorem valve (p q : Op) : advance p (controller p q)=q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  revert a b c d
  decide +kernel

theorem cost (l : List Op) : (adapt l).length=10+l.length := by
  have z (p : Op) : (back p l).length=l.length+1 := by
    induction l generalizing p with
    | nil => rfl
    | cons q l ih => rw [back,List.length_cons,ih,List.length_cons]
  rw [adapt,size,List.length_append,z,show rail.length=9 by rfl]
  omega

theorem Feed.drive4 (g : Feed x t j (drive l)) (a : read4 x t j=stage l) :
    Feed x t (j+4) l := by
  induction l generalizing t with
  | nil => trivial
  | cons q l ih =>
    rw [drive,Feed] at g
    have z : step (stage (q::l)) (pull (stage (q::l)) (stage l))=stage l :=
      edgeRule q (firstPair l) (firstPair l.tail)
    rw [Feed]
    exact ⟨by rw [nextPair,a];rfl,ih g.2 (by rw [readStep,a,g.1,z])⟩

theorem Feed.drive2 (g : Feed x t j (back p l)) (a : port x t (j+2)=p) :
    Feed x (t+1) (j+2) l := by
  induction l generalizing p t with
  | nil => trivial
  | cons q l ih =>
    rw [back,Feed] at g
    have z : port x (t+1) (j+2)=q := by rw [portStep,a,g.1,valve]
    rw [Feed]
    exact ⟨z,ih g.2 z⟩

abbrev Ten := Op × State
def ten (x : Row) (t : Nat) (j : Int) : Ten := (port x t (j+2),read8 x t (j+2))
def change (s : Ten) (p : Op) := (advance s.1 p,tick s.2 s.1)

theorem Feed.tenStep (g : Feed x t j (p::l)) :
    ten x (t+1) j=change (ten x t j) p := by
  rw [Feed] at g
  rw [ten,portStep,step8,g.1]
  rfl

theorem Feed.tenRun {w : List Op} (g : Feed x t j (l++w)) :
    ten x (t+l.length) j=l.foldl change (ten x t j) := by
  induction l generalizing t with
  | nil => rfl
  | cons q l ih =>
    rw [List.cons_append] at g
    have a := g.tenStep
    rw [Feed] at g
    rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega,
      ih g.2,a,List.foldl_cons]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
