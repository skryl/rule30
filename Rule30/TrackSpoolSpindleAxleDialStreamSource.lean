import Rule30.TrackSpoolSpindleAxleDialStreamToggle
import Rule30.TrackSpoolSpindleAxleDialSource

/-!
One source-site change on the actual unbounded board selects the
entire alternative trajectory, including all the recurrent reads.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Stream
open Bank (Entry Boot eval Mark)
open Ruler (frame)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6700

def Follows (x : Row) (T u L : Nat) (f : Schedule) (b : Bool) :=
  ∀i,Visits (frame x (dateAt T i-u)) (atRecord T i) L (f i) (value f b i)

def Driven (x : Row) (T u L : Nat) (z : Int) (f : Schedule) (b : Bool) :=
  let y := frame x u
  y (z+6)=b ∧ Run x T L f b ∧ (∀n,Changed x T L f b n) ∧
    ∀d,let v := Reel.change y z d
       v (z+6)=d ∧ (∀i,i≠z+6 → v i=y i) ∧ Follows v T u L f d

variable {T u i L : Nat} {x : Row} {z : Int} {b d : Bool}

theorem same (x : Row) (T : Nat) (f : Schedule) :
    Agree (row x T f) x (port T) := by
  intro i l
  rw [row,if_neg (by unfold port at l;unfold register Bank.register Bank.start;omega),
    plant,if_neg (by omega)]

theorem feedback (h : Mark x T u L z b) (f : Schedule) (d : Bool) :
    Follows (Reel.change (frame (row x T f) u) z d) T u L f d := by
  intro i
  let j := atRecord T i
  let y := Reel.change (frame (row x T f) u) z d
  let w := take f (i+1)
  let a := amended x T u z d w
  have eq : Agree y a (move j) := by
    have v := covers x T f (i+1)
    rw [next] at v
    intro k l
    unfold y a w amended Reel.change HiddenTile.Cascade.set
    rw [v.front _ _ l]
  obtain ⟨s,g⟩ := injected h d w
  have a' : State (frame a (dateAt T i-u)) j (value f d i) [f i] := by
    have r : w=take f i++[f i] := stepTake _ _
    have m := @State.prefixRun (frame a (beginAt T-u)) (register T) d
      (take f i) [f i] (by rw [←r];exact s)
    rw [←Ruler.add,sizeTake,show beginAt T-u+span i=dateAt T i-u by
      have := h.early;have := (ordered T 0).1;unfold dateAt;omega] at m
    exact m
  apply renew a' (eq.front _)
  intro k l
  rw [eq.front _ _ (by have := (ordered T 0).2.2.2;unfold move j atRecord line;omega),
    show dateAt T i-u=beginAt T-u+span i by
      have := h.early;have := (ordered T 0).1;unfold dateAt;omega,Ruler.add]
  exact Pulse.front g _ _ l

theorem driven (h : Mark x T u L z b) (f : Schedule) :
    Driven (row x T f) T u L z f b := by
  refine ⟨?_,all h.boot f,changed h.boot f,?_⟩
  · rw [(same x T f).front _ _ (by
      have := h.place;have := Bank.distances T 0;unfold port;omega)]
    exact h.raw
  intro d
  exact ⟨if_pos rfl,fun _ p => if_neg p,feedback h f d⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Stream
