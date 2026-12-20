import Rule30.TrackSpoolSpindleAxleDialLayout
import Rule30.TrackSpoolSpindleAxleBankSource

/-!
The actual selected high-phase letter is the physical cause of the
initial controller. Its one-cell change reruns every downstream write
from the corresponding register, without changing the bank.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Bank (Entry Mark eval)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

def amended (x : Row) (T u : Nat) (z : Int) (d : Bool) (w : List Entry) :=
  Reel.change (frame (plant x T w) u) z d

variable {x : Row} {T u L : Nat} {z : Int} {b : Bool}

theorem intact (h : Mark x T u L z b) (d : Bool) (w : List Entry) :
    Start (frame (amended x T u z d w) (T-u)) 0 (Ruler.pulse (!d))
      (pads (Bank.gap T 0)++script w) := by
  have a := h.place
  have l := h.early
  have t := Bank.distances T 0
  have east (i : Int) (r : port T≤i) :
      frame (amended x T u z d w) (T-u) i =
      frame (Reel.change (frame x u) z d) (T-u) i := by
    refine Ruler.same (a:=port T) ?_ _ i r
    intro k p
    rw [amended,Reel.change,Reel.change,HiddenTile.Cascade.set,HiddenTile.Cascade.set,
      clean _ _ _ _ _ p]
  have west (i : Int) (r : i<port T) :
      frame (amended x T u z d w) (T-u) i=frame (plant x T w) T i := by
    conv => rhs;rw [←Nat.add_sub_of_le l,Ruler.add]
    apply light_cone
    intro k _ e
    rw [amended,Reel.change,HiddenTile.Cascade.set,if_neg (by
      unfold Bank.fence Bank.guard at t;unfold port at r;omega),Nat.add_sub_of_le l]
  have s := (safe h.boot w).copy west
  have r : port T+20*↑(Bank.gap T 0)=0 := by unfold port Bank.port;omega
  have f := addPads s (by unfold port Bank.port;omega) (Bank.gap T 0) (by
    intro i p v
    rw [east _ p]
    have g := left (h.change d) i (by omega)
    rwa [view,Int.zero_add] at g)
  rw [r] at f
  refine ⟨f,?_⟩
  intro i l
  rw [east _ (by omega)]
  exact (h.change d).1.reg _ l

theorem injected (h : Mark x T u L z b) (d : Bool) (w : List Entry) :
    State (frame (amended x T u z d w) (beginAt T-u)) (register T) d w ∧
    Pulse.Blank (frame (amended x T u z d w) (beginAt T-u)) L := by
  have v := Start.skip (pads (Bank.gap T 0)) (intact h d w)
  have q := padsScore (Bank.gap T 0) (Ruler.pulse (!d))
  rw [q.1,q.2.1,q.2.2,←Ruler.add,show (0:Int)-↑(20*Bank.gap T 0:Nat)=port T by
    unfold port Bank.port;omega] at v
  have t := enter v
  rw [←Ruler.add,show T-u+12*Bank.gap T 0+Bank.beginTime=beginAt T-u by
      have := h.early;unfold beginAt Bank.beginAt;omega] at t
  refine ⟨t,?_⟩
  have a : Pulse.Blank (frame (amended x T u z d w) (T-u)) L := by
    intro i r
    refine Eq.trans (Ruler.same (x:=amended x T u z d w)
      (y:=Reel.change (frame x u) z d) (a:=0) ?_ _ _ (by omega)) ((h.change d).2 i r)
    intro k e
    rw [amended,Reel.change,Reel.change,HiddenTile.Cascade.set,HiddenTile.Cascade.set,
      clean _ _ _ _ _ (by have := Bank.distances T 0;unfold port;omega)]
  have f := ordered T w.length
  rw [←Nat.add_sub_of_le (show T-u≤beginAt T-u by omega),Ruler.add]
  exact Pulse.front a _

theorem sent (h : Mark x T u L z b) (d : Bool) (w : List Entry) :
    Launch (frame (amended x T u z d w) (endAt T w.length-u))
      (target T w.length) L (!(eval w d)) := by
  obtain ⟨s,c⟩ := injected h d w
  rw [show endAt T w.length-u=beginAt T-u+(span w.length+Bank.endTime) by
      have := h.early;have := (ordered T 0).1;unfold endAt;omega,Ruler.add]
  exact ⟨s.out,Pulse.front c _⟩

theorem input (h : Mark x T u L z b) (w : List Entry) (n : Nat) :
    Bank.Input (receiver x T w n) u (z+6+↑u-offset T w.length n) b w := by
  have q := h.boot
  have p := h.place
  have o := ordered T w.length
  have e : u≤endAt T w.length := by have := h.early;omega
  have a : target T w.length≤z := by omega
  have m : frame (plant x T w) u (z+6)=b :=
    (clean _ _ _ _ _ (by have := Bank.distances T 0;unfold port;omega)).trans h.raw
  refine ⟨?_,station q w n,?_⟩
  · rw [receiver,Station.free (l:=by
      unfold offset Station.point Station.cutoff;omega),offset,
      show target T w.length+Station.point (endAt T w.length) n-↑u+
        (z+6+↑u-(target T w.length+Station.point (endAt T w.length) n))=z+6 by omega]
    exact m
  intro d
  refine ⟨if_pos rfl,fun _ l=>if_neg l,?_⟩
  exact (Bank.branch (n:=n) (aligned q.2.1 _) e a (west q w) (sent h d w)).result

theorem inputMemory (h : Mark x T u L z b) (w : List Entry) (n : Nat) (d : Bool) :
    Repeats (frame (Reel.change (frame (layout x T w n) u) z d) (beginAt T-u))
      (register T) L d w := by
  obtain ⟨s,c⟩ := injected h d w
  have g : Agree (Reel.change (frame (layout x T w n) u) z d) (amended x T u z d w)
      (target T w.length) := by
    intro i l
    rw [amended,Reel.change,Reel.change,HiddenTile.Cascade.set,HiddenTile.Cascade.set,
      (east x T w n).front _ _ l]
  refine s.repeats (g.front _) ?_
  intro i l
  rw [g.front _ _ (by have := ordered T w.length;omega)]
  exact c _ l

end Rule30.TrackSpool.Spindle.Axle.Dial
