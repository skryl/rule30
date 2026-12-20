import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnModify

/-!
At the checkpoint, the edited row contains the same live register
and all the pending effects of the changed input. Translate that
continuation to ordinary Rule 30 sites and times.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5800

variable {z : Row} {j e i : Int} {n k t m T s : Nat} {b v d x y : Bool}

theorem saved (z : Row) (a : t≤s) (f : j+2*↑(s-t:Nat)≤i+6) (T : Nat) (d : Bool) :
    Below (checkpoint z j T t i d s) (frame (frame z 1) s) 405 := by
  intro r l
  have q : shift j T+r<j := by unfold shift edge;omega
  rw [checkpoint,view,Guard.lower _ a i d f _ q,home,focus,view,
    show -(shift j T)+(shift j T+r)=r by omega]

theorem turned (h : Pulse.Blank z e) (q : j≤e)
    (p : Pending z j (T+wait (128*n) v) true) (a : 12∣T)
    (l : t≤age k) (f : j+2*↑(age k-t:Nat)≤i+6) (o : age k≤T)
    (u : Pending (Guard.changed z t i d (age k)) j (T-age k+wait (128*m) b) true)
    (w : Row) (x y : Bool) :
    After (checkpoint (fit z w j e T x y) j T t i d (age k))
      x y (result x y) k (leadTime T-k+m) b := by
  have c := entry (blank h q T) (bound q T) w x y (sync p a)
  have g : k≤leadTime T+n := by unfold leadTime;unfold age at o;omega
  exact c.resume g (saved _ l f T d) (revise h q p a l f o u w x y)

def point (j : Int) (T t : Nat) (i : Int) := Guard.pin i t (shift j T-1)
def edit (z : Row) (j : Int) (T t : Nat) (i : Int) (d : Bool) :=
  Guard.trial z (1+t) (point j T t i) d

theorem chart (z : Row) (j : Int) (T : Nat) :
    Rule30.run z 1=view (home z j T) (shift j T-1) := by
  funext r
  rw [view,home,view,frame,show -(shift j T)+(shift j T-1+r)+↑(1:Nat)=r by omega]

theorem branch (z : Row) (j i : Int) (T t : Nat) (d : Bool) (l : t≤s) :
    Rule30.run (edit z j T t i d) (s-t) =
      view (checkpoint z j T t i d s) (-1-↑s) := by
  have g : edit z j T t i d=Guard.trial (view (home z j T) (shift j T-1))
      t (Guard.pin i t (shift j T-1)) d := by
    rw [edit,point,←chart,Guard.trial,Guard.trial,run_add]
  rw [g,Guard.branch,Nat.add_sub_of_le l]
  funext r
  rw [view,view,checkpoint,view,show shift j T-1-↑s+r=shift j T+(-1-↑s+r) by omega]

theorem physical (l : t≤age k)
    (h : After (checkpoint z j T t i d (age k)) x y (result x y) k m b)
    {r : Nat} (g : r≤m) :
    Has (Rule30.run (edit z j T t i d) (tick 1 (k+r)-(1+t))) (siteAt (k+r)) 5
      (Guard.Octet.output (signal x b m r) (!(result x y)) (value x y (result x y) (k+r))) := by
  intro u e
  have a := h r g u e
  rw [show tick 1 (k+r)-(1+t)=age k-t+(144+12288*r) by
        unfold tick;unfold age at *;omega,
    run_add,branch _ _ _ _ _ _ l,Guard.probe,
    show -1-↑(age k)+(siteAt (k+r)+↑u)-↑(144+12288*r:Nat)=4+↑u by
      unfold age siteAt;omega]
  exact a

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
