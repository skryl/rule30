import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoStock

/-!
Alter one upstream mark during execution. At the next clock
boundary the old receiver and the new pending time coexist
in one row of the altered evolution.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5800

def checkpoint (z : Row) (j : Int) (T t : Nat) (i : Int) (d : Bool) (u : Nat) :=
  view (Guard.changed (home z j T) t i d u) (Stock.shift j T)
def point (j : Int) (T t : Nat) (i : Int) := Guard.pin i t (Stock.shift j T)
def alter (z : Row) (j : Int) (T t : Nat) (i : Int) (d : Bool) :=
  Guard.trial z t (point j T t i) d

variable {z a : Row} {s : Pulse.State} {i j : Int} {b d v : Bool} {n k m T t r : Nat}

theorem Loaded.later (h : Loaded z s n v) (l : k≤n)
    (q : Below a (frame z (age k)) 405) (g : Pending a 201 (wait (128*m) d) true) :
    At a 201 (128*m) d ∧ Has (frame a 102) 6 51 (seed (exec s k)) := by
  have w := Turn.later h.1 (k:=128*k) (by omega)
  rw [←Ruler.add,show 12+96*(128*k)=age k by unfold age;omega] at w
  have f := ongoing (Guard.Octet.start h.1) h.2 l
  rw [←Ruler.add,←Ruler.add,show 12+(102+12288*k)=age k+102 by unfold age;omega,Ruler.add] at f
  refine ⟨⟨?_,g⟩,?_⟩
  · intro i u
    rw [q _ (by omega)]
    exact w.1 i u
  intro i u
  rw [f i u,frame,frame]
  symm
  exact light_cone (fun _ _ e=>q _ (by omega))

theorem revise (p : Pending z j (T+wait (128*n) v) true) (a : 12∣T)
    (l : t≤age k) (f : j+2*↑(age k-t:Nat)≤i+6) (o : age k≤T)
    (u : Pending (Guard.changed z t i d (age k)) j (T-age k+wait (128*m) b) true)
    (s : Pulse.State) :
    Pending (checkpoint (fit z j T s) j T t i d (age k)) 201
      (wait (128*(Stock.leadTime T-k+m)) b) true := by
  have g : 12∣age k := by unfold age;omega
  have r := Stock.output u (by unfold wait;omega) (Stock.align T)
  rw [←Stock.altered p a l f o g,show T-age k+wait (128*m) b+(216+12*Stock.align T)=
      wait (128*(Stock.leadTime T-k+m)) b by
        unfold wait Stock.align Stock.leadTime age;unfold age at o;omega] at r
  apply Stock.pendingView
  rw [show Stock.shift j T+201=Stock.edge j (Stock.align T) by unfold Stock.shift;omega]
  exact r.east (Guard.same (beyond z j T s) _ _ _ _)

theorem saved (z : Row) (a : t≤r) (f : j+2*↑(r-t:Nat)≤i+6) (T : Nat) (d : Bool) :
    Below (checkpoint z j T t i d r) (frame z r) 405 := by
  intro m l
  have q : Stock.shift j T+m<j := by unfold Stock.shift Stock.edge;omega
  rw [checkpoint,view,Guard.lower _ a i d f _ q,home,focus,view,
    show -(Stock.shift j T)+(Stock.shift j T+m)=m by omega]

theorem branch (z : Row) (j i : Int) (T t : Nat) (d : Bool) (l : t≤r) :
    Rule30.run (alter z j T t i d) (r-t) =
      view (checkpoint z j T t i d r) (-↑r) := by
  have g : z=view (home z j T) (Stock.shift j T) := by
    funext m;rw [view,home,view,show -(Stock.shift j T)+(Stock.shift j T+m)=m by omega]
  have e : alter z j T t i d=Guard.trial (view (home z j T) (Stock.shift j T))
      t (Guard.pin i t (Stock.shift j T)) d := by rw [←g];rfl
  rw [e,Guard.branch,Nat.add_sub_of_le l]
  funext m
  rw [view,view,checkpoint,view,
    show Stock.shift j T-↑r+m=Stock.shift j T+(-↑r+m) by omega]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
