import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderDrive

/-!
The reset is a ten-tick physical transfer. The consumed flag on
the old ray 8 selects the next instruction bit at ray 10. The new
flag at ray 14 is cleared for both cases, regardless of all six
previously unconstrained rays in the new footprint.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Commands (Op)
open Carrier (ray)
set_option maxRecDepth 8700
set_option maxHeartbeats 5700000

def window (h a b c d e f : Bool) : Ten :=
  ((true,true),(false,h,a,b),c,d,e,f)

theorem landing : ∀h a b c d e f,
    let s := rail.foldl change (window h a b c d e f)
    s.1=zero ∧ tick s.2 zero=entry (!h) false := by
  decide +kernel

variable {x : Row} {t : Nat} {j : Int} {l : List Op} {h : Bool}

theorem Cursor.view (g : Cursor x t j l (entry false h)) :
    ten x t (j+4)=window h (ray x t (j+9)) (ray x t (j+10))
      (ray x t (j+11)) (ray x t (j+12)) (ray x t (j+13)) (ray x t (j+14)) := by
  have f := congrArg Prod.snd g.data
  change read4 x t (j+4)=(true,true,false,h) at f
  have a := congrArg Prod.fst f
  have b := congrArg (fun z:Bits=>z.2.1) f
  have c := congrArg (fun z:Bits=>z.2.2.1) f
  have d := congrArg (fun z:Bits=>z.2.2.2) f
  simp only [read4] at a b c d
  unfold ten port read8 read4
  rw [show j+4+2-1=j+4+1 by omega,a,b,
    show j+4+2+1=j+4+3 by omega,c,show j+4+2+2=j+4+4 by omega,d,
    show j+4+2+3=j+9 by omega,show j+4+2+4=j+10 by omega,
    show j+10+1=j+11 by omega,show j+10+2=j+12 by omega,
    show j+10+3=j+13 by omega,show j+10+4=j+14 by omega]
  rfl

theorem Cursor.advance (g : Cursor x t j (adapt l) (entry false h)) :
    Cursor x (t+10) (j+6) l (entry (!h) false) := by
  have f : Feed x t j (drive (rail++back zero l)) := g.input
  have a : read4 x t j=stage (rail++back zero l) := congrArg Prod.fst g.data
  have r := f.drive4 a
  have e := r.tenRun
  have d := r.drop
  rw [g.view,show rail.length=9 by rfl] at e
  rw [show rail.length=9 by rfl] at d
  have z := landing h (ray x t (j+9)) (ray x t (j+10))
    (ray x t (j+11)) (ray x t (j+12)) (ray x t (j+13)) (ray x t (j+14))
  rw [←e] at z
  have p : port x (t+9) (j+4+2)=zero := z.1
  rw [show t+10=t+9+1 by omega,show j+6=j+4+2 by omega]
  exact ⟨d.drive2 p,by rw [step8,p];exact z.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
