import Rule30.TrackSpoolSpindleWatchFourLatch

/-!
A control intervention in either half-turn. At a live probe, one
generated cell selects the entire alternative output. Every western
cell of the continuing program remains unchanged.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Latch
open Ruler (frame)
open HiddenTile.Cascade (set)
open Quotient.Delay.Select (steps)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500

def sample (z : Row) (v : Bool) := frame z ((gate v).ticks-2)
def point (j : Int) (v : Bool) := j-↑(gate v).width+12
def trial (z : Row) (j : Int) (v : Bool) :=
  set (sample z v) (point j v) (!(sample z v (point j v)))

variable {z : Row} {j : Int} {v x c : Bool}

theorem edit (h : Port z j (key x c)) (s : StripPlan.Ready z j [gate v]) (l : hot v x c=true) :
    sample z v (point j v)=pin v x c ∧
    trial z j v (point j v) = !pin v x c ∧
    (∀i,i≠point j v → trial z j v i=sample z v i) ∧
    Port (frame (trial z j v) 2) (j-↑(gate v).width)
      (key (first v (altX v x) (altC v c)) (second v (altX v x) (altC v c))) ∧
    ∀i,i<j-↑(gate v).width → frame (trial z j v) 2 i=frame z (gate v).ticks i := by
  obtain ⟨u,g⟩ := ready h s
  have a : sample z v (point j v)=pin v x c := (g 12 (by decide)).trans (checked v x c u).1
  have m := HiddenTile.Cascade.edit g 12 (!pin v x c)
  rw [(checked v x c u).2.2 l] at m
  refine ⟨a,by rw [trial,HiddenTile.Cascade.set,if_pos rfl,a],fun i r => by rw [trial,HiddenTile.Cascade.set,if_neg r],?_,?_⟩
  · rw [trial,a]
    exact (steps m 2).trim (Nat.le_refl _) (checked v (altX v x) (altC v c) u).2.1
  intro i r
  rw [trial,distant _ _ (by unfold point;omega),sample,←Ruler.add,
    Nat.sub_add_cancel (by cases v <;> decide)]

theorem changed (v x c : Bool) :
    if v then first v (altX v x) (altC v c) = !(first v x c)
    else second v (altX v x) (altC v c) = !(second v x c) := by
  cases v <;> cases x <;> cases c <;> decide

end Rule30.TrackSpool.Spindle.Watch.Four.Latch
