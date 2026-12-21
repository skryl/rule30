import Rule30.LampStopCarrier29RimQuarterDuetBridgeWindow
import Rule30.LampStopCarrier29RimQuarterDuetBridgeExecution

/-! A previously used controller accepts the next computed high
on the same physical stock. It suffices for the part actually crossed by
the program to have returned. The unused suffix may still be changing. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Controller
open Rearm (Machine West)

def aperture (c : Controller) (a : Bank) := c.span+903+31344*a.length
def stack (c : Controller) (a : Bank) (s : RingScan.Tape) :=
  c.store (Return.body (expand a) s)

variable {x : Row} {n r j i h k m u : Nat} {d b : Bool}
    {s : RingScan.Tape} {c : Controller} {a : Bank}

theorem exposed (v : Tap.Working x (n+9717) r b)
    (w : Agree (West (frame x 8) (n+9717+11)) (c.stack a s) (c.aperture a+u))
    (stamp force : Bool) :
    let z := Mediator.atHigh x (n+9717) stamp force
    let bit := decide (0<r) ^^ stamp ^^ force
    Partial (frame z (c.delay a)) (n+c.width a)
      (code false (Return.tally (c.run bit) a)) s u := by
  obtain ⟨g,e⟩ := Window.prepared v (c.stack a s)
  have q := produce (a:=a) (c:=c) g e stamp force
  dsimp only
  refine restrict ?_ q
  rw [show n+c.width a+u=n+9717+11+(c.aperture a+u) by unfold width aperture;omega]
  exact Window.enough v w stamp force

theorem before
    (v : Machine x n (code d r) (c.install d j a s)) (l : j≤r)
    (t : 31+k<2^(5+h)) (e : i+Mixed.rounds h k m=j) (z : c.aperture a+u≤2*k)
    (stamp force : Bool) :
    let y := frame x (date d i)
    let bit := decide (i<r) ^^ stamp
    let changed := Mediator.atHigh y (n+9717) stamp force
    (Sentry.firing (Mediator.atLabel y (n+9717) stamp) (n+9717) ↔ bit=false) ∧
    changed (-↑(n+9727:Nat))=(bit ^^ force) ∧
    Partial (frame changed (c.delay a)) (n+c.width a)
      (code false (Return.tally (c.run (bit ^^ force)) a)) s u := by
  obtain ⟨g,w⟩ := Mixed.prior (s:=c.stack a s) v l t e
  rw [moment,Ruler.add] at w
  have f := exposed (c:=c) (a:=a) (s:=s) (u:=u) g
    (fun i b => w i (Nat.lt_of_lt_of_le b z)) stamp force
  have p := (Mediator.seen g stamp).2
  have q := (Mediator.signal g stamp force).1
  have r : decide (0<r-i)=decide (i<r) := by rw [decide_eq_decide];omega
  rw [r] at p q f
  exact ⟨p,q,f⟩

theorem running
    (v : Machine x n (code d r) (c.install d j a s)) (l : j≤r)
    (t : 31+k<2^(5+h)) (e : i+Mixed.rounds h k m=j) (z : c.aperture a≤2*k) :
    (Sentry.firing (frame x (date d i+1)) (n+9717) ↔ i=r) ∧
    frame x (moment d i) (-↑(n+9727:Nat))=decide (i<r) ∧
    Arrival (frame x (moment d i+c.delay a)) (n+c.width a) 0
      (29*code false (Return.tally (c.run (decide (i<r))) a)) := by
  have f := before (u:=0) v l t e z false false
  dsimp only at f
  simp only [Bool.xor_false,Mediator.ordinary,decide_eq_false_iff_not] at f
  rw [Ruler.add x (moment d i),moment,Ruler.add,Ruler.add]
  exact ⟨f.1.trans (by omega),f.2.1,f.2.2.live⟩

end Adjust.Quarter.Duet.Bridge.Controller
end Rule30.LampStop.Carrier29.Rim
