import Rule30.MovingReelFinitePath

/-! Rewind the bank and the head together. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
variable (d : Dock) (k : Nat) (v : Bool)
def board : Row := fun j =>
  if j<d.pin-2 then Mint.start.load (route k d.m) (j-(d.pin-2))
  else d.board v j
def seed := Edge.rewind (board d k v) (d.bound+d.pin) d.time
def launch := lead (d.time+24) d.m+17+speed*k+1103

theorem bounded (i : Int) (l : d.bound+d.pin<i) : board d k v i=false := by
  have q := d.pos
  rw [board,if_neg (by omega),d.bounded v _ l]

theorem mounted : run (seed d k v) d.time=board d k v :=
  (Edge.restored (bounded d k v) d.time).1

theorem support (i : Int) (l : d.bound+d.head<i) : seed d k v i=false :=
  (Edge.restored (bounded d k v) d.time).2 0 (Nat.zero_le _) i (by unfold Dock.head at l;omega)

theorem finite : Edge.Finite (seed d k v) := ⟨_,support d k v⟩

theorem contact : run (seed d k v) d.time d.pin=v := by
  rw [mounted,board,if_neg (by omega),←d.mounted,d.contact]

theorem birth : Producing (view (run (seed d k v) d.time) (dest d.m+13))
    (route k d.m) .start (decode v) := by
  rw [mounted,show dest d.m+13=d.pin-2 by unfold Dock.pin;omega]
  constructor
  · intro j l
    rw [view,board,if_pos (by omega),show d.pin-2+j-(d.pin-2)=j by omega]
  · have g := (show Producing _ _ _ _ from d.source v).pins
    rw [d.mounted,show dest d.m+13=d.pin-2 by unfold Dock.pin;omega] at g
    intro i l
    rw [g i l,view,view,board,if_neg (by omega)]
  exact Or.inl rfl

theorem arrives : Delivered (run (seed d k v) (lead (d.time+24) d.m)) k (initial v) := by
  have a := Producing.take (birth d k v)
  rw [show view (run (seed d k v) d.time) (dest d.m+13)=
      Twin.after (run (seed d k v) d.time) 0 (dest d.m+13) by rfl,
    Twin.combine,show dest d.m+13+ -13=dest d.m by omega,(Mint.initial _).1,decode.answer] at a
  have g := Carry.arrive (x:=run (run (seed d k v) d.time) 24) (k:=k) (m:=d.m) (v:=v) a
  simpa only [←run_add,d.even,lead,show decide (0%2=1)=false by decide,
    show decide (0=1)=false by decide,Bool.xor_false] using g

theorem released : Nine.Trigger (view (run (seed d k v) (launch d k)) (-863))
    (departure (Retry.table (phase (initial v) k).readout.tally)) := by
  have g := (arrives d k v).taken.last.free
  unfold launch
  rw [run_add,run_add,run_add]
  exact g

end Finite
end Retry
end Rule30.MovingReel
