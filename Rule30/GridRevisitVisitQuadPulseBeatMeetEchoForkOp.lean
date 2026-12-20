import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkRun
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioChoose

/-!
The generated implication bit survives in the outgoing marker and chooses a later arithmetic operation. It selects between loading a constant and adding to the unbounded incoming count. Both execute with the same timing and the same continuation.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Twin.Stage
open Field.Pair.Trio

structure Op where
  u : Bool
  v : Bool
  write : Nat
  add : Nat
  deriving Repr

def Op.test (o : Op) := fire o.u o.v
def Op.next (o : Op) (i : Nat) := if o.test then o.write else i+o.add
def Op.ticks (o : Op) := 168+Words.duration (o.write+o.add)+240
def Op.rays (o : Op) := 262+Words.rays (o.write+o.add)+354
def Op.rewards (o : Op) (s : Tape) := Words.choose 0 o.write o.add false (Reset.setup s)
def Op.slot (o : Op) (s : Tape) := load o.u o.v (o.rewards s)

variable {x s : Tape} {n i : Nat} {o : Op}

theorem Op.size (o : Op) :
    o.ticks=1464+1392*(o.write+o.add) ∧ o.rays=2176+2080*(o.write+o.add) := by
  unfold ticks rays Words.duration Words.rays Words.periods;omega

theorem Op.after (hn : 2≤n) {a : Bool}
    (h : Running x n (if a then 0 else 4*i) (!a))
    (d : drop x n=o.rewards s) :
    let y := steps x (Words.duration (o.write+o.add)+240)
    let m := n+Words.rays (o.write+o.add)+354
    Future y m ((stack (4*(if a then o.write else i+o.add))).reverse++fence) ∧
    drop y m=s := by
  rw [show (if a then 0 else 4*i)=4*(if a then 0 else i) by cases a <;> rfl] at h
  rw [Op.rewards] at d
  obtain ⟨u,b⟩ := Words.act hn h d
  have k : (if a then 0 else i)+Words.select o.write o.add (!a)=
      (if a then o.write else i+o.add) := by cases a <;> simp [Words.select]
  rw [Nat.zero_add,k] at u
  rw [Nat.zero_add] at b
  dsimp only
  rw [steps_add]
  exact Reset.convert (by omega) u b

theorem Op.step (hn : 2≤n) (h : Future x n ((stack (4*i)).reverse++fence))
    (d : drop x n=o.slot s) :
    steps x 6 (n+16)=o.test ∧
    Future (steps x o.ticks) (n+o.rays) ((stack (4*o.next i)).reverse++fence) ∧
    drop (steps x o.ticks) (n+o.rays)=s := by
  rw [slot] at d
  obtain ⟨g,q,r⟩ := run hn h d
  have e := Op.after (a:=o.test) (i:=i) (o:=o) (by omega) q r
  rw [ticks,rays,steps_add,steps_add,←Nat.add_assoc,←Nat.add_assoc]
  dsimp only at e
  rw [steps_add] at e
  exact ⟨g,e⟩

theorem Op.forced (hn : 2≤n) (h : Future x n ((stack (4*i)).reverse++fence))
    (d : drop x n=o.slot s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Future (steps y (o.ticks-6)) (n+o.rays) ((stack (4*o.write)).reverse++fence) ∧
    drop (steps y (o.ticks-6)) (n+o.rays)=s := by
  rw [slot] at d
  obtain ⟨q,r⟩ := intervention hn h d
  have e := Op.after (a:=true) (i:=i) (o:=o) (by omega) q r
  dsimp only
  rw [show o.ticks-6=162+(Words.duration (o.write+o.add)+240) by unfold ticks;omega,
      steps_add,rays,←Nat.add_assoc,←Nat.add_assoc]
  exact e

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
