import Rule30.LampStopCarrier29RimQuarterDuetBridgeRegister
import Rule30.LampStopCarrier29RimQuarterDuetBridgeInput

/-! The counter can accept a computed high directly or receive the
output of any finite unary program on that high. The old working register
executes the residual count on the original rays. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Address
open Rearm (Machine)

abbrev Route := Option (List Line.Command)

def flight : Route → Nat
  | none => 0
  | some cs => 84+88*cs.length

def action : Route → Bool → Bool
  | none => id
  | some cs => Line.eval cs

def receiver : Route → RingScan.Tape → RingScan.Tape
  | none,t => t
  | some cs,t => Line.line Line.header (Line.load cs t)

def initial (d : Bool) (j : Nat) (p : Route) (i s : Nat) :=
  arrange d j (receiver p (lowerTape i s))

def ray (n : Nat) (p : Route) := n+9727+2*flight p
def momentAt (d : Bool) (j : Nat) (p : Route) := moment d j+flight p

variable {x : Row} {n i r s j : Nat} {b d : Bool} {p : Route}

theorem route (h : Rule30.Counter.ready i≤s)
    (g : Contact x n r b (receiver p (lowerTape i s))) (stamp force : Bool) :
    live (frame (Mediator.atHigh x n stamp force) (flight p))
      (n+10+2*flight p) i s (action p (decide (0<r) ^^ stamp ^^ force)) := by
  cases p with
  | none =>
    rw [flight,Ruler.origin]
    exact capture h g.working g.west stamp force
  | some cs =>
    have v := (Line.start (s:=Line.load cs (lowerTape i s))
      g.working g.west stamp force).execute
    rw [←Ruler.add,show n+179+176*cs.length=n+10+2*(84+88*cs.length)+1 by omega] at v
    exact controlled h v

theorem assigned (h : Rule30.Counter.ready i≤s)
    (g : Machine x n (code d r) (initial d j p i s)) (l : j≤r) (stamp force : Bool) :
    let y := frame x (date d j)
    let fired := decide (j<r) ^^ stamp
    let bit := fired ^^ force
    let z := Mediator.atHigh y (n+9717) stamp force
    (Sentry.firing (Mediator.atLabel y (n+9717) stamp) (n+9717) ↔ fired=false) ∧
    z (-↑(n+9727:Nat))=bit ∧
    live (frame z (flight p)) (ray n p) i s (action p bit) := by
  have a := contact (s:=receiver p (lowerTape i s)) g l
  have u := (Mediator.seen a.working stamp).2
  have v := (Mediator.signal a.working stamp force).1
  have w := route h a stamp force
  have z : decide (0<r-j)=decide (j<r) := by rw [decide_eq_decide];omega
  rw [z] at u v w
  exact ⟨u,v,w⟩

theorem execution (h : Rule30.Counter.ready i≤s)
    (g : Machine x n (code d r) (initial d j p i s)) (l : j≤r) :
    Tap.Working (frame x (date d j)) (n+9717) (r-j) (!d) ∧
    (Sentry.firing (frame x (date d j+1)) (n+9717) ↔ j=r) ∧
    frame x (moment d j) (-↑(n+9727:Nat))=decide (j<r) ∧
    live (frame x (momentAt d j p)) (ray n p) i s (action p (decide (j<r))) := by
  have v := assigned h g l false false
  dsimp only at v
  simp only [Bool.xor_false,Mediator.ordinary,decide_eq_false_iff_not] at v
  rw [momentAt,Ruler.add x (moment d j),moment,Ruler.add x (date d j) 8,
    Ruler.add x (date d j) 1]
  exact ⟨(contact g l).working,v.1.trans (by omega),v.2⟩

end Adjust.Quarter.Duet.Bridge.Address
end Rule30.LampStop.Carrier29.Rim
