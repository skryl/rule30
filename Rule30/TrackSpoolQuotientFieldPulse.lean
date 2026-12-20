import Rule30.TrackSpoolQuotientField
import Rule30.TrackSpoolQuotientFieldClock

/-!
The two template histories apply to an actual held output and protect
all 2388 addresses of its next cycle. Each address displays the bit at
a fixed clock. A later common clock clears its right-hand neighbor.
-/
namespace Rule30.TrackSpool.Quotient.Field
open Grid.Revisit.PhaseCounter.Wheel.Hold (Held ready)
open HiddenFollow.Phase (State body)
open HiddenFollow.Phase.Tap (Supply plane)
open HiddenTile.Fir (view)
open Plan.Packed (join)
open Packet (Has)
open Ruler (frame)

variable {x : Row} {j : Int} {b : Bool} {s : State}

theorem source_has (h : s.On x j) (u : Supply x j s.phase) :
    Has (view x (j-2388)) 0 (2388+s.width)
      (join 1 2388 (join 1 1194 (body true (s.phase+13)) (body true s.phase)) s.code) := by
  have f : Has (view x (j-2388)) 0 1194 (body true (s.phase+13)) := by
    intro i l
    rw [view,Int.zero_add,show j-2388+↑i=j-↑(1194:Nat)-↑(1194:Nat)+↑i by omega]
    exact (u.tail.head i l).symm
  have g : Has (view x (j-2388)) (0+↑(1194:Nat)) 1194 (body true s.phase) := by
    intro i l
    rw [view,show j-2388+(0+↑(1194:Nat)+↑i)=j-↑(1194:Nat)+↑i by omega]
    exact (u.head i l).symm
  have z : Has (view x (j-2388)) (0+↑(2388:Nat)) s.width s.code := by
    intro i l
    rw [view,show j-2388+(0+↑(2388:Nat)+↑i)=j+↑i by omega]
    exact (h i l).symm
  exact (f.append g).append z

theorem entry (h : Held x j (mark b)) :
    Has (frame (view x (j-2388)) (delay b)) 0 (route b).width (route b).word := by
  have u : Supply x j 30 := fun n => ((ready j 30) n).congr (fun r l => (h.2 r l).symm)
  have v : Supply (frame x (delay b)) j (source b).phase := by
    cases b
    · exact u.wait h.1.1 h.1.2.2
    exact u.wait h.1.1 h.1.2.2
  have p : (source b).On (frame x (delay b)) j := by
    cases b <;> exact h.1.2.1
  rw [plane]
  exact source_has p v

theorem see (h : Held x j (mark b)) (t i : Nat) (g : t≤1780)
    (l : i<(atTick b t).width) :
    frame x (8+t) (j-2388+↑i)=(atTick b t).word.testBit i := by
  have d : delay b≤8 := by cases b <;> decide
  have p := Path.visible (verified b) (TagRelay.Sixteen.Ending.begin (entry h))
    (show 8-delay b+t≤1788-delay b by omega)
  rw [←Ruler.add,show delay b+(8-delay b+t)=8+t by omega,plane,
    ←Path.append,←lane,←atTick] at p
  have a := p _ l
  rw [Int.zero_add,view] at a
  exact a.symm

theorem ray (h : Held x j (mark b)) (i : Nat) (l : i<2388) :
    frame x (signal i) (j-2388+↑i)=b ∧
    frame x (gate i) (j-2388+↑i+1)=false := by
  obtain ⟨a,d,_⟩ := clocks i l
  obtain ⟨q,w,e,v⟩ := sample i l b
  rw [signal,gate,show j-2388+↑i+1=j-2388+↑(i+1:Nat) by omega,
    see h _ _ (by omega) q,see h _ _ d e,w,v]
  exact ⟨rfl,rfl⟩

end Rule30.TrackSpool.Quotient.Field
