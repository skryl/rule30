import Rule30.Quad.GliderChoiceMeet0
import Rule30.Quad.GliderChoiceClear
import Rule30.Quad.GliderChoiceSet
import Rule30.Quad.GliderChoiceMeet1
import Rule30.Quad.GliderChoiceLowStart
import Rule30.Quad.GliderChoiceLow
import Rule30.Quad.GliderChoiceHighStart
import Rule30.Quad.GliderChoiceHigh

/-! The routing instruction applies a unary Boolean function.
The transfer uses a newly written selector, including in a
separate experiment in which only that selector is changed. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Reach Stable Port)

def choose (d : Pair) (q : Bool) := Table.pick d.1 d.2 q

theorem drivePath (b q : Bool) : Reach (driver b q) (Table.goal b) := by
  cases b <;> cases q
  · exact fun {_} {_} => driver00Pass.seq driver0EndPass (by decide) (by decide)
  · exact fun {_} {_} => driver01Pass.seq driver0EndPass (by decide) (by decide)
  · exact fun {_} {_} => driver10Pass.seq driver1EndPass (by decide) (by decide)
  exact fun {_} {_} => driver11Pass.seq driver1EndPass (by decide) (by decide)

theorem meterPath (q v : Bool) : Reach (meter q v) (finish v) := by
  have zero : Reach (merge 2) (output 2) := fun {_} {_} =>
    meter0EarlyPass.seq meter0EndPass (by decide) (by decide)
  have one : Reach (merge 3) (output 3) := fun {_} {_} =>
    meter1EarlyPass.seq meter1EndPass (by decide) (by decide)
  cases v <;> cases q
  · exact fun {_} {_} => meter00Pass.seq zero (by decide) (by decide)
  · exact fun {_} {_} => meter01Pass.seq zero (by decide) (by decide)
  · exact fun {_} {_} => meter10Pass.seq one (by decide) (by decide)
  exact fun {_} {_} => meter11Pass.seq one (by decide) (by decide)

variable {x : Row} {j : Int} {q v : Bool} {d : Pair}

theorem fields (h : Has x j 2753 (card d)) :
    x (j+2269)=d.1 ∧ x (j+2268)=d.2 := by
  obtain ⟨a,b⟩ := d
  exact ⟨(h 2269 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel),
    (h 2268 (by decide)).symm.trans (by cases a <;> cases b <;> decide +kernel)⟩

theorem instruction (h : Has x j 2753 (card d)) (p : Port x (j+2753) q) :
    Stable x j 0 2114 ∧ Port (frame x 2114) j (choose d q) := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b
  · rw [show choose (false,false) q=false by cases q <;> decide]
    exact drivePath false q (h.append p)
  · have z := Table.carryOn h p.signal
    rw [show choose (false,true) q=q by cases q <;> decide]
    exact z
  · have r : Table.Stored x j true false := h.replace (Nat.le_refl _) (by decide +kernel)
    exact Table.cross r p
  rw [show choose (true,true) q=true by cases q <;> decide]
  exact drivePath true q (h.append p)

theorem transmit (h : Has x j 3760 transfer) (p : Table.Signal x (j+3760) q v) :
    Stable x j 36 (time v) ∧ Port (frame x (time v)) j (!v) := by
  have z := meterPath q v (h.append p)
  simp only [meter,finish,Nat.add_sub_cancel_left] at z
  exact z

end Rule30.Quad.Glider.Choice
