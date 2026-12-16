import Rule30.MovingReelRetryTravel
import Rule30.CopperDartPlan

/-! A right-bounded Queue rank can occupy the high pin at any
prepared date. The only subsequent operations are Rule 30 steps. -/
namespace Rule30.MovingReel
namespace Retry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open ForwardLoom.Braid (view)
open Ruler (frame)

def decode (v : Bool) : Register := ⟨!v,true,true⟩
theorem decode.answer (v : Bool) : (decode v).answer=v := by decide +revert

structure Dock where
  r : Copper.Dart.Ray
  bound : Int
  stop : ∀i>bound,r.x i=false
  pos : 0≤bound
  time : Nat
  m : Nat
  room : 17*(time+24)+600≤6*m
  even : m%2=0

namespace Dock
variable (d : Dock) (v : Bool)
def pin := dest d.m+15
def head := d.pin-↑d.time
def board : Row := fun j =>
  if j<d.pin-2 then Mint.start.load (line d.m) (j-(d.pin-2))
  else if j=d.pin-2 then true else if j=d.pin-1 then false
  else if j=d.pin then v else d.r.x (j-d.pin)
def initialRow := Edge.rewind (d.board v) (d.bound+d.pin) d.time

theorem bounded (i : Int) (l : d.bound+d.pin<i) : d.board v i=false := by
  have k := d.pos
  rw [board,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    d.stop _ (by omega)]

theorem mounted : run (d.initialRow v) d.time=d.board v :=
  (Edge.restored (d.bounded v) d.time).1

theorem support (i : Int) (l : d.bound+d.head<i) : d.initialRow v i=false :=
  (Edge.restored (d.bounded v) d.time).2 0 (Nat.zero_le _) i (by unfold head at l;omega)

theorem contact : run (d.initialRow v) d.time d.pin=v := by
  rw [d.mounted,board,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem east (i : Int) (l : d.pin<i) : d.board v i=d.r.x (i-d.pin) := by
  rw [board,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem source : Source (run (d.initialRow v) d.time) d.m (decode v) := by
  rw [d.mounted,Source,show dest d.m+13=d.pin-2 by unfold pin;omega]
  constructor
  · intro j l
    rw [view,board,if_pos (by omega),show d.pin-2+j-(d.pin-2)=j by omega]
  · have a := rawHolds (view (d.board v) (d.pin-2))
    simp only [view,board,show d.pin-2+2=d.pin by omega,
      show d.pin-2+1=d.pin-1 by omega,Int.add_zero,
      if_neg (show ¬d.pin<d.pin-2 by omega),if_neg (show d.pin≠d.pin-2 by omega),
      if_neg (show d.pin≠d.pin-1 by omega),if_pos rfl,
      if_neg (show ¬d.pin-1<d.pin-2 by omega),if_neg (show d.pin-1≠d.pin-2 by omega),
      if_neg (show ¬d.pin-2<d.pin-2 by omega)] at a
    exact a
  exact Or.inl rfl

theorem newBit : run (d.initialRow v) (d.time+14) (d.pin-10)=v := by
  rw [run_add,pin,show dest d.m+15-10=dest d.m+5 by omega,(d.source v).result,decode.answer]

theorem passage : Journey (d.initialRow v) (d.time+24) d.m v := by
  refine ⟨d.room,?_⟩
  have z := (d.source v).contact
  rwa [←run_add,decode.answer] at z

theorem report (t : Nat) :
    (lamp.fires (run (d.initialRow v) t) ↔
      run (d.initialRow v) d.time d.pin=false ∧ rings (d.time+24) d.m t) ∧
    (watch (d.initialRow v) t ↔
      run (d.initialRow v) d.time d.pin=false ∧ rings (d.time+24) d.m t) := by
  rw [d.contact]
  exact (d.passage v).signal d.even _

end Dock
end Retry
end Rule30.MovingReel
