import Rule30.MovingReelRegister
import Rule30.CyclicScanTwinBridge

/-! A twelve-tick connection from the three literal Rule 110 pins to
the programmable five-state machine. The four recurrent triples give
exactly its four standard pair inputs, in cycle order. -/
namespace Rule30.MovingReel
open CyclicScan ForwardLoom.Braid Two.Feedback
open Routing (Op)
open Routing.Op (LeftEq readied)

def Register.label (s : Register) : Twin.Bits := (s.c || (!s.a && s.b),s.b)

def datum (z : Twin.Bits) : Register := ⟨!z.1 && z.2,z.2,z.1 && !z.2⟩

theorem Register.identify (s : Register) (h : s.ok=true) : datum s.label=s := by
  cases s;decide +revert

theorem datum.ok (z : Twin.Bits) : (datum z).ok=true := by rcases z with ⟨a,b⟩;decide +revert

theorem datum.label (z : Twin.Bits) : (datum z).label=z := by rcases z with ⟨a,b⟩;decide +revert

def promote : Op := ⟨12,23,1183974,12⟩

theorem promote.safe : promote.Safe := Twin.protectedOp (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem promote.test (s : Register) (h : s.ok=true) :
    Twin.check promote 3 8 (pins s.a s.b s.c) (Five.packet (Twin.take s.label)) 6=true := by
  cases s;decide +revert +kernel

theorem Register.promote {s : Register} {x y : Row} (h : s.placed x) (c : s.ok=true)
    (l : LeftEq x (MovingReel.promote.load y)) :
    Five.Held (Twin.after x 12 (-11)) y (Twin.take s.label) := by
  obtain ⟨p,q⟩ := readied promote.safe l
  rw [show Twin.after x 12 (-11)=MovingReel.promote.turn x from
    (Twin.turn MovingReel.promote x (-11) (by decide)).symm]
  exact ⟨q,Relay.act (k:=6) p h (by decide)
    (Twin.tested (by decide) (promote.test s c))⟩

def collect (y : Row) := (device false).load (promote.load y)
def Register.tally (s : Register) := (s.next false).label

theorem Register.collect {s : Register} {x y : Row} (h : s.placed x)
    (l : LeftEq x (MovingReel.collect y)) :
    run x 14 (-6)=s.answer ∧
      Five.Held (Twin.after x 26 (-19)) y (Twin.take s.tally) := by
  obtain ⟨g,a⟩ := Register.step (m:=false) (y:=MovingReel.promote.load y) h l
    (by intro e;contradiction)
  have p := Register.promote a (Register.closed _ _) g
  rw [show onward x=Twin.after x 14 (-8) by
    funext i;rw [onward,Twin.after,view];congr 1;omega,Twin.combine] at p
  refine ⟨?_,p⟩
  have f := (Register.cells a).2.2
  rw [Register.next] at f
  simpa only [Bool.not_not,onward] using f

end Rule30.MovingReel
