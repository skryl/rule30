import Rule30.LampStopCarrier29RimQuarterDuetBridgeNandLine

/-! The computed value goes to a paired command bank. A list of
NANDs can also start from the old moving zero test and be reused through
the controller interface. -/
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
open Rearm (West Machine)
namespace Binary.Nand
open Rapid (bit)
open Double (endAt)

def offset (ds : List Bool) := 6*ds.length+438
def widthAt (ds : List Bool) (q : Bank) := offset ds+914+31344*q.length
def date (ds : List Bool) (q : Bank) := 3*ds.length+279+(632+22712*q.length)
def setup (ds : List Bool) (q : Bank) (s : RingScan.Tape) :=
  store ds (Return.body (expand q) s)
def tally (ds : List Bool) (q : Bank) (d : Bool) := Return.tally (eval ds d) q

variable {x : Row} {n : Nat} {s : RingScan.Tape} {a b c : Bool} {ds : List Bool} {q : Bank}

theorem run (e : West x n=setup ds q s) :
    Machine (frame x (date ds q)) (n+widthAt ds q) (Bridge.code false (tally ds q (bit x n))) s := by
  obtain ⟨g,w⟩ := decoded (ds:=ds) (s:=Return.body (expand q) s) e
  have y := Return.runBank (by omega) g w
  rw [scaled,width,←Ruler.add,
    show 632+2839*(8*q.length)=632+22712*q.length by omega,
    show n+6*ds.length+438+(914+3918*(8*q.length))=n+widthAt ds q by
      unfold widthAt offset;omega] at y
  exact y

theorem cascade (h : 2≤n) (g : Double.input x n a b c)
    (e : West x n=Double.loaded (setup ds q s)) :
    Machine (frame x (12+date ds q)) (n+6+widthAt ds q)
      (Bridge.code false (tally ds q (endAt a b c))) s := by
  obtain ⟨f,w⟩ := Double.two h g e
  rw [Ruler.add,←f]
  exact run w

end Binary.Nand

def nands (ds : List Bool) : Controller where
  span := 449+6*ds.length
  time := 3*ds.length+279
  run := Binary.Nand.eval ds
  store := Binary.Nand.store ds
  relay {x n r b s} _ a w stamp force := by
    have e := Binary.Nand.decoded ((Mediator.west a stamp force).trans w)
    rw [Rapid.bit,show 1-↑(n+11:Nat) = -↑(n+10:Nat) by omega,
      (Mediator.signal a stamp force).1,show n+11+6*ds.length+438=n+(449+6*ds.length) by omega] at e
    exact e

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
