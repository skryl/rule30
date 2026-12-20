import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderAdvance

/-!
A matched pair of nine-tick adapters. The same landing positions and
date work for either polarity. This lets a fresh operand pair choose
a local inversion of the incoming flag without precomputing that flag.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Commands (Op)
open Carrier (ray)
set_option maxRecDepth 8100
set_option maxHeartbeats 6300000

def selectRail (d : Bool) := Register.pulses (if d then "00002323" else "00002030")
def route (d : Bool) (l : List Op) := drive (selectRail d ++ back zero l)

theorem routeTable : ∀z h a b c d e f,
    let s := (selectRail z).foldl change (window h a b c d e f)
    s.1=zero ∧ tick s.2 zero=entry (h ^^ z) false := by
  decide +kernel

theorem routeCost (d : Bool) (l : List Op) : (route d l).length=9+l.length := by
  have z (p : Op) : (back p l).length=l.length+1 := by
    induction l generalizing p with
    | nil => rfl
    | cons q l ih => rw [back,List.length_cons,ih,List.length_cons]
  rw [route,size,List.length_append,z,show (selectRail d).length=8 by cases d <;> rfl]
  omega

variable {x : Row} {t : Nat} {j : Int} {l : List Op} {d h : Bool}

theorem Cursor.route (g : Cursor x t j (route d l) (entry false h)) :
    Cursor x (t+9) (j+6) l (entry (h ^^ d) false) := by
  have f : Feed x t j (drive (selectRail d++back zero l)) := g.input
  have a : read4 x t j=stage (selectRail d++back zero l) := by
    have z := congrArg Prod.fst g.data
    cases d <;> exact z
  have r := f.drive4 a
  have e := r.tenRun
  have u := r.drop
  rw [g.view,show (selectRail d).length=8 by cases d <;> rfl] at e
  rw [show (selectRail d).length=8 by cases d <;> rfl] at u
  have z := routeTable d h (ray x t (j+9)) (ray x t (j+10))
    (ray x t (j+11)) (ray x t (j+12)) (ray x t (j+13)) (ray x t (j+14))
  rw [←e] at z
  have p : port x (t+8) (j+4+2)=zero := z.1
  rw [show t+9=t+8+1 by omega,show j+6=j+4+2 by omega]
  exact ⟨u.drive2 p,by rw [step8,p];exact z.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
