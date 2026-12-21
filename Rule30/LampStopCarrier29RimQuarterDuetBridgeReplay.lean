import Rule30.LampStopCarrier29RimQuarterDuetBridgeRepeat
import Rule30.LampStopCarrier29RimQuarterDuetBridgeLiteral

/-! Earlier reads execute every instruction, including the
arithmetic update of the fresh pair. The complete outgoing trace, the
literal at the selected gate and the subsequent fresh tally are actual
measurements of the returning controller. -/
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

namespace Adjust.Quarter.Duet.Bridge.Controller
open Rearm (Machine West)

structure Scan (x : Row) (n : Nat) (b : Bool) (c : Line.Command) : Prop where
  token : Shows x n (Line.signal b)
  issued : Tap.atRay x n=Line.operand c
  effect : Tap.number (Tap.atRay (frame x 1) n)=Tap.pulse b (Tap.number (Line.operand c))

variable {x y : Row} {n r i j k h m : Nat} {d b : Bool}
    {s : RingScan.Tape} {c : Line.Command} {a : Bank} {p q : List Line.Command}


theorem Scan.from (g : Line.Active y n b (Line.load (c::p) s))
    (e : ∀i≥ -↑(n+1:Nat),x i=y i) : Scan x n b c := by
  have f (t : Nat) : trit x n t=trit y n t := by
    rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  refine ⟨fun t l => (f t).trans (g.token t l),?_,?_⟩
  · rw [←g.first.1,Tap.atRay,Tap.atRay,e _ (by omega),e _ (by omega)]
  rw [←g.first.2,Tap.atRay,Tap.atRay,Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]

theorem instruction (v : Tap.Working x (n+9717) r b)
    (w : Agree (West (frame x 8) (n+9717+11))
      ((programmed (p++c::q)).stack a s) (2*k))
    (u : (programmed (p++c::q)).aperture a≤2*k) (stamp force : Bool) :
    let z := Mediator.atHigh x (n+9717) stamp force
    Scan (frame z (84+88*p.length)) (n+9896+176*p.length)
      (Line.eval p (decide (0<r) ^^ stamp ^^ force)) c := by
  let mat := (programmed (p++c::q)).stack a s
  obtain ⟨g,e⟩ := Window.prepared v mat
  have f := (Line.start (s:=Line.load (p++c::q) (Line.receiver (Return.body (expand a) s)))
    g e stamp force).prefixRun (u:=p) (v:=c::q)
  dsimp only
  rw [Ruler.add]
  apply Scan.from f
  intro i l
  have z := Ruler.same (Window.enough v w stamp force) (84+88*p.length)
  rw [Ruler.add,Ruler.add] at z
  apply z
  simp only [aperture,programmed,List.length_append,List.length_cons] at u
  omega

theorem replay
    (v : Machine x n (code d r) ((programmed (p++c::q)).install d j a s))
    (l : j≤r) (t : 31+k<2^(5+h)) (e : i+Mixed.rounds h k m=j)
    (u : (programmed (p++c::q)).aperture a≤2*k) :
    Scan (frame x (moment d i+84+88*p.length)) (n+9896+176*p.length)
      (Line.eval p (decide (i<r))) c := by
  obtain ⟨g,w⟩ := Mixed.prior (s:=(programmed (p++c::q)).stack a s) v l t e
  rw [moment,Ruler.add] at w
  have f := instruction g w u false false
  rw [Mediator.ordinary,Bool.xor_false,Bool.xor_false,
    show decide (0<r-i)=decide (i<r) by rw [decide_eq_decide];omega] at f
  rw [Nat.add_assoc (moment d i),Ruler.add x (moment d i),moment,Ruler.add x (date d i) 8]
  exact f

end Adjust.Quarter.Duet.Bridge.Controller
end Rule30.LampStop.Carrier29.Rim
