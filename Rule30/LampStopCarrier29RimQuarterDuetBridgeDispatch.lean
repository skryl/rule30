import Rule30.LampStopCarrier29RimQuarterDuetBridgeIntervention
import Rule30.LampStopCarrier29RimQuarterDuetBridgeLiteral

/-! At any instruction, change one fresh literal in the physical
row after allowing the preceding instructions to run normally. The
original 40-trit operand, the mode and the entire suffix stay in place.
The stationary detector follows the modified result. -/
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

namespace Adjust.Quarter.Duet.Bridge.Launch
open Rearm (Machine)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)

def whenAt (K M : Nat) (p : List Line.Command) := trial K M+84+88*p.length
def rayAtGate (p : List Line.Command) := 9898+176*p.length
def remains (q : List Line.Command) (a : Bank) := 88*q.length+177+(632+22712*a.length)
def decodes (a : Bank) (s : RingScan.Tape) :=
  Line.receiver (Return.body (expand a) s)
def editedRow (K M : Nat) (p : List Line.Command) (c : Line.Command)
    (q : List Line.Command) (a : Bank) (w : List Bool) :=
  let z := programmed (p++c::q)
  patch true (run (board K M z a w) (whenAt K M p))
    (site K M z a (whenAt K M p) (rayAtGate p))
def retuned (K M : Nat) (p : List Line.Command) (c : Line.Command)
    (q : List Line.Command) (a : Bank) (w : List Bool) (t : Nat) :=
  if t<whenAt K M p then run (board K M (programmed (p++c::q)) a w) t
  else run (editedRow K M p c q a w) (t-whenAt K M p)
def alternate (p : List Line.Command) (c : Line.Command) (q : List Line.Command)
    (a : Bank) (w : List Bool) :=
  Return.tally (Line.eval (Line.invert c::q) (Line.eval p (live w))) a

variable {K M n : Nat} {x : Row} {b : Bool} {s : RingScan.Tape} {w : List Bool}

theorem readToBank (a : Bank) (cs : List Line.Command)
    (m : 2≤n) (v : Line.Active x n b (Line.load cs (decodes a s))) :
    Machine (frame x (remains cs a)) (n+176*cs.length+234+914+31344*a.length)
      (code false (Return.tally (Line.eval cs b) a)) s := by
  have e := v.execute
  obtain ⟨g,h⟩ := Line.receive (s:=Return.body (expand a) s) (by omega) e.token e.west
  have y := Return.runBank (by omega) g h
  rw [scaled,width,←Ruler.add,←Ruler.add,
    show 632+2839*(8*a.length)=632+22712*a.length by omega,
    show n+176*cs.length+234+(914+3918*(8*a.length))=
      n+176*cs.length+234+914+31344*a.length by omega,←Nat.add_assoc] at y
  exact y

variable (p : List Line.Command) (c : Line.Command) (q : List Line.Command) (a : Bank)

theorem present (h : fits K M w) :
    let z := programmed (p++c::q)
    Line.Active (frame (raw K M z a w) (whenAt K M p)) (rayAtGate p)
      (Line.eval p (live w))
      (Line.load (c::q) (decodes a (Chain.closer false (final K M z a)))) := by
  have g := Controller.active (u:=p) (v:=c::q)
    (launch (programmed (p++c::q)) a h) (Nat.le_add_right _ _)
  rw [←Ruler.add,show decide (delay M<delay M+w.count true)=live w by
        unfold live;rw [decide_eq_decide];omega,
    show Wall.boot (16*K)+(moment true (delay M)+84+88*p.length)=whenAt K M p by
      unfold whenAt trial origin moment;omega] at g
  exact g

theorem finishes (K M : Nat) :
    whenAt K M p+remains (Line.invert c::q) a=after K M (programmed (p++c::q)) a := by
  simp only [whenAt,remains,after,programmed,Controller.delay,List.length_append,List.length_cons]
  omega

theorem consequence (h : fits K M w) :
    let z := programmed (p++c::q)
    let y := Sentry.flip (frame (raw K M z a w) (whenAt K M p)) (rayAtGate p)
    Machine (frame y (remains (Line.invert c::q) a)) (port z a)
      (code false (alternate p c q a w)) (Chain.closer false (final K M z a)) := by
  have g := readToBank a _ (by unfold rayAtGate;omega) (present p c q a h).retune
  rw [show rayAtGate p+176*(Line.invert c::q).length+234+914+31344*a.length=
      port (programmed (p++c::q)) a by
        simp only [rayAtGate,port,Controller.width,programmed,List.length_append,List.length_cons]
        omega] at g
  exact g

theorem different (h : fits K M w) (t : Nat) :
    detector.fires (retuned K M p c q a w t) ↔
      t=alarmDate K M (programmed (p++c::q)) a ∧ alternate p c q a w=0 := by
  rw [retuned]
  split
  · rw [alarm _ _ h]
    have l : after K M (programmed (p++c::q)) a≤alarmDate K M (programmed (p++c::q)) a := by
      unfold alarmDate Dock.date HiddenTile.Turn.report final
      omega
    have e := finishes p c q a K M
    omega
  simp only [editedRow]
  rw [full,flip]
  exact detects (consequence p c q a h) (finishes p c q a K M) t (by omega)

end Adjust.Quarter.Duet.Bridge.Launch
end Rule30.LampStop.Carrier29.Rim
