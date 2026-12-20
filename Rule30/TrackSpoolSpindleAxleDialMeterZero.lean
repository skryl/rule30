import Rule30.TrackSpoolSpindleAxleDialMeterBoard

/-!
A fixed-age trit receiver. An on-time pulse transfers its payload.
A pulse at least twelve ticks late emits the zero controller instead.
Only 26 cells in front of an ordinary 24-cell end seam are specified.
The response is another valid command input in both cases.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
open Ruler (frame)
open Packet (Has trit agree evolve)
open Weighted (seam)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200

def cap := 0x17734b2
def base := Plan.Packed.join 1 26 cap (seam 0)
def active (b : Bool) := Plan.Packed.join 1 50 base (trit.state (Ruler.pulse (!b)))
def wait := Plan.Packed.join 1 26 (evolve base 12) (seam 0)
def Seen (x : Row) (j : Int) (b : Bool) := Has x (j-50) 16 (trit.state (key b))

theorem atOnce : ∀b : Bool,agree 16 (evolve (active b) 24) (trit.state (key b))=true := by
  decide +kernel
theorem missed : agree 16 (evolve wait 12) (trit.state (key false))=true := by
  decide +kernel

variable {x : Row} {j : Int} {b : Bool}

theorem attach (h : Has x (j-50) 26 cap) (s : Border x j) :
    Has x (j-50) 50 base :=
  h.append (by rw [show j-50+↑(26:Nat)=j-24 by omega]; exact s)

theorem early (h : Has x (j-50) 50 base)
    (s : Has x j 16 (trit.state (Ruler.pulse (!b)))) :
    Seen (frame x 24) j b := by
  have f : Has x (j-50) 66 (active b) :=
    h.append (by rw [show j-50+↑(50:Nat)=j by omega];exact s)
  exact (Dial.advance (b:=16) f 24 (by decide)).replace (Nat.le_refl _) (atOnce b)

theorem late (h : Has x (j-50) 50 base) (s : Border (frame x 12) j) :
    Seen (frame x 24) j false := by
  have a := Dial.advance (b:=26) h 12 (by decide)
  have f : Has (frame x 12) (j-50) 50 wait :=
    a.append (by rw [show j-50+↑(26:Nat)=j-24 by omega];exact s)
  rw [show 24=12+12 by decide,Ruler.add]
  exact (Dial.advance (b:=16) f 12 (by decide)).replace (Nat.le_refl _) missed

theorem pin (h : Seen x j b) : x (j-42)=b := by
  have u := h 8 (by decide)
  rw [show j-50+↑(8:Nat)=j-42 by omega] at u
  rw [←u]
  cases b <;> rfl

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
