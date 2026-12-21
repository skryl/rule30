import Rule30.LampStopCarrier29RimQuarterDuetBridgeInput
import Rule30.LampStopCarrier29RimQuarterDuetBridgeController
import Rule30.LampStopCarrier29RimQuarterDuetBridgeBank

/-! The selected unary program controls a new tally. Every intermediate
instruction sees a 40-trit physical signal, including at appointments
strictly after the old register began to count. -/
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

namespace Adjust.Quarter.Duet.Bridge
namespace Controller
open Rearm (Machine West)

def delay (c : Controller) (a : Bank) := c.time+(632+22712*a.length)
def width (c : Controller) (a : Bank) := 9717+c.span+914+31344*a.length

def install (c : Controller) (d : Bool) (j : Nat) (a : Bank) (s : RingScan.Tape) :=
  mount d (Sensor.install false d j (c.store (Return.body (expand a) s)))

variable {x : Row} {n r j : Nat} {s : RingScan.Tape} {b d : Bool} {c : Controller} {a : Bank}

theorem started (h : Machine x n (code d r) (install c d j a s)) (l : j≤r) :
    let y := frame x (date d j)
    Tap.Working y (n+9717) (r-j) (!d) ∧
    West (frame y 8) (n+9717+11)=c.store (Return.body (expand a) s) := by
  have v := contact (s:=c.store (Return.body (expand a) s)) h l
  exact ⟨v.working,v.west⟩

theorem produce (h : Tap.Working x (n+9717) r b)
    (w : West (frame x 8) (n+9717+11)=c.store (Return.body (expand a) s))
    (stamp force : Bool) :
    let z := Mediator.atHigh x (n+9717) stamp force
    let issued := c.run (decide (0<r) ^^ stamp ^^ force)
    Machine (frame z (c.delay a)) (n+c.width a)
      (code false (Return.tally issued a)) s := by
  obtain ⟨g,f⟩ := c.relay (by omega) h w stamp force
  have e := Return.runBank (by omega) g f
  rw [scaled,Bridge.width,←Ruler.add,
    show 632+2839*(8*a.length)=632+22712*a.length by omega,
    show n+9717+c.span+(914+3918*(8*a.length))=n+c.width a by unfold width;omega] at e
  exact e

theorem execute (h : Machine x n (code d r) (install c d j a s)) (l : j≤r)
    (stamp force : Bool) :
    let y := frame x (date d j)
    let test := decide (j<r) ^^ stamp
    let z := Mediator.atHigh y (n+9717) stamp force
    (Sentry.firing (Mediator.atLabel y (n+9717) stamp) (n+9717) ↔ test=false) ∧
    z (-↑(n+9727:Nat))=(test ^^ force) ∧
    Machine (frame z (c.delay a)) (n+c.width a)
      (code false (Return.tally (c.run (test ^^ force)) a)) s := by
  obtain ⟨g,w⟩ := started h l
  have v := produce (c:=c) (a:=a) g w stamp force
  have e := (Mediator.seen g stamp).2
  have f := (Mediator.signal g stamp force).1
  have u : decide (0<r-j)=decide (j<r) := by rw [decide_eq_decide];omega
  rw [u] at e f v
  exact ⟨e,f,v⟩

theorem ordinary (h : Machine x n (code d r) (install c d j a s)) (l : j≤r) :
    (Sentry.firing (frame x (date d j+1)) (n+9717) ↔ j=r) ∧
    frame x (moment d j) (-↑(n+9727:Nat))=decide (j<r) ∧
    Machine (frame x (moment d j+c.delay a)) (n+c.width a)
      (code false (Return.tally (c.run (decide (j<r))) a)) s := by
  have v := execute h l false false
  dsimp only at v
  simp only [Bool.xor_false,Mediator.ordinary,decide_eq_false_iff_not] at v
  rw [Ruler.add x (moment d j),moment,Ruler.add,Ruler.add]
  exact ⟨v.1.trans (by omega),v.2⟩

theorem active {u v : List Line.Command}
    (h : Machine x n (code d r) (install (programmed (u++v)) d j a s)) (l : j≤r) :
    Line.Active (frame x (moment d j+84+88*u.length)) (n+9896+176*u.length)
      (Line.eval u (decide (j<r)))
      (Line.load v (Line.receiver (Return.body (expand a) s))) := by
  obtain ⟨g,w⟩ := started h l
  have f := (Line.start (s:=Line.load (u++v) (Line.receiver (Return.body (expand a) s)))
    g w false false).prefixRun (u:=u) (v:=v)
  rw [Mediator.ordinary,Bool.xor_false,Bool.xor_false,
    show decide (0<r-j)=decide (j<r) by rw [decide_eq_decide];omega] at f
  rw [Ruler.add,Ruler.add,moment,Ruler.add]
  exact f

end Controller
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
