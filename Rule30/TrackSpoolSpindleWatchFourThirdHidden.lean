import Rule30.TrackSpoolSpindleWatchFourThirdMeter

/-!
The usual twelve-site port can be identical in two runs with
different next results. The extra generated site at offset 13 alone
steers the second plate in these cases.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Third
open Ruler (frame)
open StripPlan (Part)
set_option maxRecDepth 6500
set_option maxHeartbeats 5500000

def hidden (z : Row) (j : Int) (d : Bool) := HiddenTile.Cascade.set z (j+13) d
def small (b : Bool) := state false b

theorem twins : ∀b d : Bool,
    result (small b) b=3 ∧ (record (small b) b).testBit 13=b ∧
    HiddenTile.Cascade.change (record (small b) b) 13 d=record (small d) d ∧
    add (small d) d=state d false := by
  decide +kernel

variable {z : Row} {j : Int} {b : Bool} {ps : List Part}

theorem equalPort (h : Triple z j (small b) b) :
    Port z j 3 ∧ z (j+13)=b := by
  have a := h.port
  rw [(twins b b).1] at a
  exact ⟨a,(h 13 (by decide)).trans (twins b b).2.1⟩

theorem patch (h : Triple z j (small b) b) (d : Bool) :
    Triple (hidden z j d) j (small d) d := by
  have a := HiddenTile.Cascade.edit h 13 d
  rw [(twins b d).2.2.1] at a
  exact a

theorem control (h : Triple z j (small b) b) (s : StripPlan.Ready z j (meter::ps))
    (d : Bool) :
    Port z j 3 ∧ z (j+13)=b ∧
    Port (hidden z j d) j 3 ∧ hidden z j d (j+13)=d ∧
    (∀i,i≠j+13 → hidden z j d i=z i) ∧
    Port (frame (hidden z j d) 15) (j-23) (state d false) ∧
    (crossing (frame (hidden z j d) 15) (j-23)=true ↔ d=true) ∧
    StripPlan.Ready (frame (hidden z j d) 15) (j-23) ps := by
  have a := patch h d
  have p : StripPlan.Ready (hidden z j d) j (meter::ps) := by
    intro i r
    rw [hidden,HiddenTile.Cascade.set,if_neg (by omega),s i r]
  obtain ⟨g,v⟩ := read a p
  have y := g.port
  rw [(twins b d).2.2.2] at y
  exact ⟨(equalPort h).1,(equalPort h).2,(equalPort a).1,(equalPort a).2,
    fun i l => by rw [hidden,HiddenTile.Cascade.set,if_neg l],y,
    g.test.trans (by cases d <;> decide),v⟩

end Rule30.TrackSpool.Spindle.Watch.Four.Third
