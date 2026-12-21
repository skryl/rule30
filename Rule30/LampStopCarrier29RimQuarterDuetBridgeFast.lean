import Rule30.LampStopCarrier29RimQuarterDuetBridgeRapid
import Rule30.LampStopCarrier29RimQuarterDuetBridgeExecution

/-! The raw gate sequence is a controller with the same
two causal interventions and the same paired command continuation as
the longer forty-trit gate sequence. -/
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
namespace Rapid

def store (cs : List Line.Command) (s : RingScan.Tape) := load cs (Line.terminal s)

variable {n : Nat} {x : Row} {s : RingScan.Tape} {cs : List Line.Command}

theorem decoded (e : West x n=store cs s) :
    Pair.Signal (frame x (3*cs.length+279)) (n+6*cs.length+438) 0 0
      (some (Line.eval cs (bit x n))) ∧
    West (frame x (3*cs.length+279)) (n+6*cs.length+438)=s := by
  obtain ⟨g,w⟩ := execute (s:=Line.terminal s) e
  have f := Line.flag (s:=s) w
  rw [←g,Ruler.add]
  exact f

def left (cs : List Line.Command) (a : Bank) := 3*cs.length+279+(632+22712*a.length)

theorem bank (a : Bank) (e : West x n=store cs (Return.body (expand a) s)) :
    Machine (frame x (left cs a)) (n+6*cs.length+438+914+31344*a.length)
      (code false (Return.tally (Line.eval cs (bit x n)) a)) s := by
  obtain ⟨g,f⟩ := decoded e
  have y := Return.runBank (by omega) g f
  rw [scaled,width,←Ruler.add,
    show 632+2839*(8*a.length)=632+22712*a.length by omega,
    show n+6*cs.length+438+(914+3918*(8*a.length))=
      n+6*cs.length+438+914+31344*a.length by omega] at y
  exact y

end Rapid

def fast (cs : List Line.Command) : Controller where
  span := 449+6*cs.length
  time := 3*cs.length+279
  run := Line.eval cs
  store := Rapid.store cs
  relay {x n r b s} _ a w stamp force := by
    have e := Rapid.decoded ((Mediator.west a stamp force).trans w)
    rw [Rapid.bit,show 1-↑(n+11:Nat) = -↑(n+10:Nat) by omega,
      (Mediator.signal a stamp force).1,show n+11+6*cs.length+438=n+(449+6*cs.length) by omega] at e
    exact e

namespace Controller

theorem raw {x : Row} {n r j : Nat} {s : RingScan.Tape} {d : Bool} {a : Bank}
    {p q : List Line.Command}
    (h : Machine x n (code d r) (install (fast (p++q)) d j a s)) (l : j≤r) :
    let z := frame x (moment d j+3*p.length)
    let m := n+9728+6*p.length
    Rapid.bit z m=Line.eval p (decide (j<r)) ∧
    West z m=Rapid.store q (Return.body (expand a) s) := by
  obtain ⟨g,w⟩ := started h l
  have e := Rapid.stage (p:=p) (q:=q) (s:=Line.terminal (Return.body (expand a) s)) w
  have f := (Mediator.signal g false false).1
  simp only [Mediator.ordinary,Bool.xor_false] at f
  rw [Rapid.bit,Rapid.bit,show 1-↑(n+9717+11:Nat)= -↑(n+9717+10:Nat) by omega,
    f,show decide (0<r-j)=decide (j<r) by rw [decide_eq_decide];omega] at e
  dsimp only
  rw [Ruler.add,moment,Ruler.add]
  exact e

end Controller
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
