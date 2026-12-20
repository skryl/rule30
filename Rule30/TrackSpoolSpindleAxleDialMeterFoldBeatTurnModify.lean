import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnSigned
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnResume
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardTrial

/-!
Rewind is used only once, at initialization. A subsequent edit at
the generated eastern cell can be followed forward through the
actual guard and the already running octet.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
open Ruler (frame)
open Zero (Pending)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5500

variable {z : Row} {j e i : Int} {n k t m T s : Nat} {b v d : Bool}

theorem dressEast (p : Pending z 201 (charge n v) true) : Agree (dress z) z (201-24) := by
  intro r l
  rw [dress]
  split
  next a =>
    have g : Border z 201 := by simpa [Ruler.origin] using p.1 0 (by omega)
    have q := g (r-177).toNat (by omega)
    rw [show (201:Int)-24+↑(r-177).toNat=r by omega] at q
    rw [←q,show (r-9).toNat=168+(r-177).toNat by omega,←Nat.testBit_shiftRight]
    rfl
  rfl

theorem beyond (h : Pulse.Blank z e) (q : j≤e)
    (p : Pending z j (T+wait (128*n) v) true) (a : 12∣T) (w : Row) (x y : Bool) :
    Agree (home (fit z w j e T x y) j T) (extend z j (align T)) (edge j (align T)-24) := by
  have g := agree (blank h q T) (bound q T) w x y
  have u := dressEast (sync p a)
  intro r l
  have c : 201-24≤-(shift j T)+r := by unfold shift;omega
  rw [home,view,fit,g _ (by omega),u _ c,core,view,Int.add_neg_cancel_left]

theorem altered (p : Pending z j (T+wait (128*n) v) true) (a : 12∣T)
    (l : t≤s) (f : j+2*↑(s-t:Nat)≤i+6) (o : s≤T) (g : 12∣s) (d : Bool) (k : Nat) :
    Guard.changed (extend z j k) t i d s=extend (Guard.changed z t i d s) j k := by
  have u := (held p (by unfold wait;omega) k).keep (s/12) (by omega)
  rw [show 12*(s/12)=s by omega] at u
  funext r
  by_cases c : r<j
  · rw [Guard.lower _ l i d f _ c,u _ c,extend,if_pos c,extend,if_pos c]
  have e : Agree (extend z j k) z j := fun _ r=>if_neg (by omega)
  rw [Guard.same e t i d s _ (by omega),extend,if_neg c]

theorem pendingView (h : Pending z (j+201) s true) : Pending (view z j) 201 s true := by
  constructor
  · intro r a i l
    rw [focus,view,show j+(201-24+↑i)=j+201-24+↑i by omega]
    exact h.1 _ a i l
  intro i l
  rw [focus,view,show j+(201+↑i)=j+201+↑i by omega]
  exact h.2 i l

def checkpoint (u : Row) (j : Int) (T t : Nat) (i : Int) (d : Bool) (s : Nat) :=
  view (Guard.changed (home u j T) t i d s) (shift j T)

theorem revise (h : Pulse.Blank z e) (q : j≤e)
    (p : Pending z j (T+wait (128*n) v) true) (a : 12∣T)
    (l : t≤age k) (f : j+2*↑(age k-t:Nat)≤i+6) (o : age k≤T)
    (u : Pending (Guard.changed z t i d (age k)) j (T-age k+wait (128*m) b) true)
    (w : Row) (x y : Bool) :
    Pending (checkpoint (fit z w j e T x y) j T t i d (age k)) 201
      (wait (128*(leadTime T-k+m)) b) true := by
  have g : 12∣age k := by unfold age;omega
  have r := output u (by unfold wait;omega) (align T)
  rw [←altered p a l f o g,show T-age k+wait (128*m) b+(216+12*align T)=
      wait (128*(leadTime T-k+m)) b by
        unfold wait align leadTime age;unfold age at o;omega] at r
  apply pendingView
  rw [show shift j T+201=edge j (align T) by unfold shift;omega]
  exact r.east (Guard.same (beyond h q p a w x y) _ _ _ _)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock
