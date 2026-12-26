import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerCommand

/-! A physical gate, the unbounded residual count,
the new packet, and its eventual effect on the digit or its neighbor.
One control decision can change a write at unbounded distance. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial
open Meter (strip)
variable {x y : Row} {n i m j : Nat} {p q b : Bool} {s : RingScan.Tape}

def feed (i : Nat) (p q : Bool) (s : RingScan.Tape) :=
  install (group i p q) (source (prepared s))
def flight (i m : Nat) (a : Bool) := time i+976+date (sum i m a)
def site (i n : Nat) := n+width i+2019
def payload (x : Row) (n j : Nat) := strip x n (j+1)

theorem relay (l : 2≤i) (h : Machine x n (budget i m) (feed i p q s))
    (u : Arithmetic.Agree (tap i+1) s Meter.seed) :
    let a := both x n (budget i m)
    let y := frame x (flight i m a)
    let r := site i n
    a=(p&&q) ∧ Ready y r (tap i) a (low m) (payload y r (tap i)) := by
  obtain ⟨b,f⟩ := launch (s:=source (prepared s)) h
  obtain ⟨e,g⟩ := convert f
  obtain ⟨d,a,c⟩ := arithmetic i m (both x n (budget i m))
  have y := ready (by omega) e g u a (far i l)
  rw [d,c,←Ruler.add,←Ruler.add,←Nat.add_assoc] at y
  exact ⟨b,y⟩

theorem Ready.change (h : Ready x n j p q b)
    (g : ∀r≥-↑(n+j+1:Nat),y r=x r) :
    Ready y n j p q b := by
  obtain ⟨a,f,d,e,u,v⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,g _ (by omega),g _ (by omega)]
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at a
    exact a
  · rw [Ruler.same g _ _ (by omega),f]
  · exact (g _ (by omega)).trans d
  · intro i m l
    exact (g _ (by omega)).trans (e i m l)
  · exact (g _ (by omega)).trans u
  exact (g _ (by omega)).trans v

theorem Ready.effect (h : Ready x n j p q b) (m : Nat) :
    (j=6+2*m → strip (frame x (m+5)) n (j+1)=(b ^^ decide (m%2=0) ^^ (p && !q))) ∧
    (j=5+2*m → strip (frame x (m+4)) n j=(q ^^ decide (m%2=1) ^^ p)) := by
  constructor
  · intro v
    subst j
    rw [show 6+2*m+1=7+2*m by omega]
    exact h.even
  intro v
  subst j
  exact h.odd
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
