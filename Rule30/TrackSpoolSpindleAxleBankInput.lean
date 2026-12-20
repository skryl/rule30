import Rule30.TrackSpoolSpindleAxleBankLayout

/-!
The original serialization remains the causal input. Changing one
high-phase cell delivers its new value to the entire independent bank.
The read/write action is checked on the same capped board at site zero.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
open Station (reports)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6100

structure Mark (x : Row) (T u L : Nat) (z : Int) (b : Bool) : Prop where
  boot : Boot x T L b
  early : u≤T
  place : 0≤z
  raw : frame x u (z+6)=b
  change : ∀d : Bool,Launch (frame (Reel.change (frame x u) z d) (T-u)) 0 L (!d)

def amended (x : Row) (T u : Nat) (z : Int) (d : Bool) (w : List Entry) :=
  Reel.change (frame (plant x T w) u) z d

variable {x : Row} {T u L : Nat} {z : Int} {b : Bool}

theorem Mark.intact (h : Mark x T u L z b) (d : Bool) (w : List Entry) :
    Weighted.Ready (frame (amended x T u z d w) (T-u)) 0 (Ruler.pulse (!d))
      (pads (gap T w.length)++script w) := by
  have a := h.place
  have l := h.early
  have t := distances T w.length
  have east (i : Int) (r : port T w.length≤i) :
      frame (amended x T u z d w) (T-u) i =
      frame (Reel.change (frame x u) z d) (T-u) i := by
    refine Ruler.same (a:=port T w.length) ?_ _ i r
    intro k p
    rw [amended,Reel.change,Reel.change,HiddenTile.Cascade.set,HiddenTile.Cascade.set,
      clean _ _ _ _ _ p]
  have west (i : Int) (r : i<port T w.length) :
      frame (amended x T u z d w) (T-u) i=frame (plant x T w) T i := by
    conv => rhs;rw [←Nat.add_sub_of_le l,Ruler.add]
    apply light_cone
    intro k _ e
    rw [amended,Reel.change,HiddenTile.Cascade.set,if_neg (by
      unfold fence guard at t;omega),Nat.add_sub_of_le l]
  have s := (safe h.boot.1 h.boot.2.1 w).shift
    (y:=frame (amended x T u z d w) (T-u)) 0 (fun i l=>by rw [Int.add_zero,west _ l])
  rw [Int.add_zero] at s
  have r : port T w.length+20*↑(gap T w.length)=0 := by unfold port;omega
  have f := addPads s (by unfold port;omega) (gap T w.length) (by
    intro i p v
    rw [east _ p]
    have g := left (h.change d) i (by omega)
    rwa [view,Int.zero_add] at g)
  rw [r] at f
  refine ⟨f,?_⟩
  intro i l
  rw [east _ (by omega)]
  exact (h.change d).1.reg _ l

theorem Mark.sent (h : Mark x T u L z b) (d : Bool) (w : List Entry) :
    Launch (frame (amended x T u z d w) (endAt T w.length-u))
      (target T w.length) L (!(eval w d)) := by
  have s := h.intact d w
  have v := consume (pads (gap T w.length)) s
  have q := padsScore (gap T w.length) (Ruler.pulse (!d))
  rw [q.1,q.2.1,q.2.2,←Ruler.add,show (0:Int)-↑(20*gap T w.length:Nat)=port T w.length by
    unfold port;omega] at v
  have t := (enter v).out
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,show T-u+12*gap T w.length+beginTime+(time w.length+endTime)=
    endAt T w.length-u by have := h.early;unfold endAt beginAt;omega] at t
  refine ⟨t,?_⟩
  have a : Pulse.Blank (frame (amended x T u z d w) (T-u)) L := by
    intro i r
    refine Eq.trans (Ruler.same (x:=amended x T u z d w)
      (y:=Reel.change (frame x u) z d) (a:=0) ?_ _ _ (by omega)) ((h.change d).2 i r)
    intro k e
    rw [amended,Reel.change,Reel.change,HiddenTile.Cascade.set,HiddenTile.Cascade.set,
      clean _ _ _ _ _ (by have := distances T w.length;omega)]
  have f := ordered T w.length
  rw [←Nat.add_sub_of_le (show T-u≤endAt T w.length-u by omega),Ruler.add]
  exact Pulse.front a _

def Input (x : Row) (t : Nat) (p : Int) (b : Bool) (w : List Entry) :=
  let y := run x t
  y p=b ∧ (reports x ↔ eval w b=true) ∧
    ∀d : Bool,let z := HiddenTile.Cascade.set y p d
    z p=d ∧ (∀i,i≠p → z i=y i) ∧ (reports z ↔ eval w d=true)

theorem Mark.input (h : Mark x T u L z b) (w : List Entry) (n : Nat) :
    Input (receiver x T w n) u (z+6+↑u-offset T w.length n) b w := by
  have q := h.boot
  have p := h.place
  have o := ordered T w.length
  have e : u≤endAt T w.length := by have := h.early;omega
  have a : target T w.length≤z := by omega
  have m : frame (plant x T w) u (z+6)=b :=
    (clean _ _ _ _ _ (by have := (distances T w.length).2.2;omega)).trans h.raw
  refine ⟨?_,q.station w n,?_⟩
  · rw [receiver,Station.free (l:=by
      unfold offset Station.point Station.cutoff;omega),offset,
      show target T w.length+Station.point (endAt T w.length) n-↑u+
        (z+6+↑u-(target T w.length+Station.point (endAt T w.length) n))=z+6 by omega]
    exact m
  intro d
  refine ⟨if_pos rfl,fun _ l=>if_neg l,?_⟩
  exact (branch (n:=n) (aligned q.2.1 _) e a (q.west w) (h.sent d w)).result

end Rule30.TrackSpool.Spindle.Axle.Bank
