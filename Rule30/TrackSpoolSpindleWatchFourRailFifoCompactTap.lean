import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactCause
import Rule30.TrackSpoolSpindleReelFixed

/-!
A recovered Reel carrier for b is the byte X(!b). An eleven-tick
adapter places b in the second queue slot and clears the head.
No second copy of b occurs in the following stock.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
open Ruler (frame)
open StripPlan (Part)
open StripPlan.Ring (parts)
open Quotient.Delay.Select (advance steps)
set_option maxHeartbeats 6200000
set_option maxRecDepth 6200

def plate : Part := ⟨21,11,0x197d48,by decide,by decide⟩
def extension (n k : Nat) := plate::parts (plan n) 0 k
/-- The default continuation starts the two-slot FIFO. A different
suffix may use the same physically recovered letter. -/
abbrev Suffix := Nat → Nat → List Part
def Loaded (x : Row) (j : Int) (ps : List Part) (n : Nat) (endStock : Suffix := extension) :=
  ∀k,StripPlan.Ready x j (ps++endStock n k)

theorem table : ∀b : Bool,∀u : Fin 256,
    advance (2^21*(256*u.val+letter (!b))+plate.code) 11%32768=word (code b) := by
  decide +kernel

variable {x : Row} {j : Int} {ps : List Part} {p : Part} {n : Nat} {b : Bool}

variable {endStock : Suffix}

theorem Loaded.first (h : Loaded x j ps n endStock) : StripPlan.Ready x j ps := (h 0).take

theorem Loaded.next (h : Loaded x j (p::ps) n endStock) (e : StripPlan.Clear x j p) :
    Loaded (frame x p.ticks) (j-↑p.width) ps n endStock := fun k => (h k).again e

theorem receive (h : X x j (!b)) (s : Loaded x j [] n) :
    Live (frame x 11) (j-21) n 0 (code b) := by
  obtain ⟨u,v⟩ := Burst.room h (by cases b <;> decide) 8
  have g : StripPlan.Ready x j [plate] := s 0
  have t := HiddenTile.Pace.join g.first v plate.bound
  refine ⟨(steps t 11).trim (Nat.le_refl _) (table b u),?_⟩
  intro i
  have m : StripPlan.Ready x j (plate::parts (plan n) 0 (i+1)) := s (i+1)
  have a := m.again (by
    intro r e
    change r+21<22 at e
    rw [show r=0 by omega,h 0 (by decide)]
    cases b <;> rfl)
  have z := StripPlan.Ring.room (positive n) 0 (i+1)
  exact (a i z).trans (StripPlan.Ring.stock (positive n) _ _ _ z)

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
