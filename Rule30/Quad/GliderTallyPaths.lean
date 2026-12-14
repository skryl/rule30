import Rule30.Quad.GliderTallyEntry
import Rule30.Quad.GliderTallyCase0
import Rule30.Quad.GliderTallyCase1
import Rule30.Quad.GliderTallyCase2
import Rule30.Quad.GliderTallyCase3
import Rule30.Quad.GliderTallyHigh
import Rule30.Quad.GliderTallyHighMore
import Rule30.Quad.GliderTallyMath
import Rule30.Quad.GliderTallySpend

/-! Join the checked portions of each record, retaining the cuts
used to observe the two data rays at intermediate times. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Reach Stable Cut)

def midTime (a : Bool) := if a then 890 else 855
def midLength (a b : Bool) := if a then 1394 else if b then 1440 else 1445
def earlyLength (a b : Bool) := if a || b then 1709 else 1713
def lastLength (a b : Bool) := if a then (if b then 1202 else 1206) else (if b then 1210 else 1223)
def atLength (a b : Bool) := if a then (if b then 1148 else 1147) else (if b then 1149 else 1160)

def merge (a b : Bool) := spot (.probe a b) 112 2410
def high (a b : Bool) := spot (.probe a b) 650 (earlyLength a b)
def middle (a b : Bool) := spot (.probe a b) (midTime a) (midLength a b)
def before (a b : Bool) := spot (.probe a b) 1035 (lastLength a b)
def written (a b : Bool) := spot (.probe a b) 1081 (atLength a b)
def finalCut (a b : Bool) := exitAt (answer a b) (duration (.probe a b) false)

theorem startPath (a b : Bool) : Reach (entry (.probe a b) false) (merge a b) := by
  cases a <;> cases b
  · exact start0Pass
  · exact start1Pass
  · exact start2Pass
  exact start3Pass

theorem forcedPath (a b : Bool) : Reach (forced (.probe a b)) (merge a b) := by
  cases a <;> cases b
  · exact forced0Pass
  · exact forced1Pass
  · exact forced2Pass
  exact forced3Pass

theorem firstPath (a b : Bool) : Reach (merge a b) (high a b) := by
  cases a <;> cases b
  · exact first0Pass
  · exact first1Pass
  · exact first2Pass
  exact first3Pass

theorem middlePath (a b : Bool) : Reach (high a b) (middle a b) := by
  cases a <;> cases b
  · exact middle0Pass
  · exact middle1Pass
  · exact middle2Pass
  exact middle3Pass

theorem writePath (a b : Bool) : Reach (middle a b) (written a b) := by
  cases a <;> cases b
  · exact write0Pass
  · exact write1Pass
  · exact write2Pass
  exact write3Pass

theorem finishPath (a b : Bool) : Reach (written a b) (finalCut a b) := by
  cases a <;> cases b
  · exact finish0Pass
  · exact finish1Pass
  · exact finish2Pass
  exact finish3Pass

theorem beforePath (a b : Bool) : Reach (middle a b) (before a b) := by
  cases a <;> cases b
  · exact before0Pass
  · exact before1Pass
  · exact fun {_} {_} => ridgePass.seq before2Pass (by decide) (by decide)
  exact before3Pass

theorem middleTime (a b : Bool) :
    (high a b).tick ≤ (middle a b).tick ∧ (middle a b).tick ≤ (before a b).tick := by
  cases a <;> cases b <;> decide

theorem mergePath (a b : Bool) : Reach (merge a b) (middle a b) := by
  exact fun {_} {_} => Table.Reach.seq (firstPath a b) (middlePath a b) (by cases a <;> cases b <;> decide) (middleTime a b).1

theorem samplePath (a b : Bool) : Reach (merge a b) (written a b) := by
  exact fun {_} {_} => Table.Reach.seq (mergePath a b) (writePath a b)
    (Nat.le_trans (by cases a <;> cases b <;> decide) (middleTime a b).1)
    (Nat.le_trans (middleTime a b).2 (by cases a <;> cases b <;> decide))

theorem mainPath (a b : Bool) : Reach (merge a b) (finalCut a b) := by
  exact fun {_} {_} => Table.Reach.seq (samplePath a b) (finishPath a b)
    (by cases a <;> cases b <;> decide) (by cases a <;> cases b <;> decide)

theorem entryPath (c : Card) (q : Bool) : Reach (entry c q) (exitAt (value c) (duration c q)) := by
  cases c with
  | gain => cases q <;> first | exact h40Pass | exact h41Pass
  | spend => cases q <;> first | exact h50Pass | exact h51Pass
  | probe a b =>
    cases q
    · exact fun {_} {_} => Table.Reach.seq (startPath a b) (mainPath a b) (by cases a <;> cases b <;> decide)
        (by cases a <;> cases b <;> decide)
    cases a <;> cases b
    · exact h01Pass
    · exact h11Pass
    · exact h21Pass
    exact h31Pass

theorem passage {x : Row} {j : Int} {c : Card} {q : Bool}
    (e : Stored x j c q) (m : Mark x (j+2524) q) :
    Stable x j 44 (duration c q) ∧ Mark (frame x (duration c q)) j (value c) := by
  have z := entryPath c q (Has.append e m)
  simp only [entry,exitAt,Nat.add_sub_cancel_left] at z
  exact z

end Rule30.Quad.Glider.Tally
