import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeStep

/-!
One operation on an unbounded counter with two serial controls. The first chooses whether to keep the previous count. The second selects the amount added to what remains.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade
open Twin.Stage
open Field.Pair.Trio

def result (o : Op) (d : Bool) (i : Nat) :=
  if o.test then (if d then o.write else o.add) else i+o.add

def slot (o : Op) (d : Bool) (s : Tape) := join o.u o.v d (o.rewards s)
def ticks (o : Op) := 276+(Words.duration (o.write+o.add)+240)
def rays (o : Op) := 430+(Words.rays (o.write+o.add)+354)

theorem geometry (o : Op) :
    ticks o=1572+1392*(o.write+o.add) ∧ rays o=2344+2080*(o.write+o.add) := by
  unfold ticks rays Words.duration Words.periods Words.rays;omega

variable {x s : Tape} {n i : Nat} {o : Op} {a d : Bool}

def Done (x : Tape) (n i : Nat) (s : Tape) :=
  Future x n ((stack (4*i)).reverse++fence) ∧ drop x n=s

private theorem finish (hn : 2≤n)
    (e : Live x n (if a then 0 else 4*i) (!(a && d)) (o.rewards s)) :
    Done (steps x (Words.duration (o.write+o.add)+240)) (n+(Words.rays (o.write+o.add)+354))
      (if a then (if d then o.write else o.add) else i+o.add) s := by
  rw [←Nat.add_assoc]
  cases a with
  | false => exact Op.after (o:=o) (a:=false) (i:=i) hn e.1 e.2
  | true =>
    cases d with
    | false =>
      have h := Op.after (o:=o) (a:=false) (i:=0) hn e.1 e.2
      simp only [Bool.false_eq_true,if_false,Nat.zero_add] at h
      exact h
    | true => exact Op.after (o:=o) (a:=true) (i:=0) hn e.1 e.2

theorem execute (hn : 2≤n) (h : Future x n ((stack (4*i)).reverse++fence))
    (e : drop x n=slot o d s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    let z := RingScan.replace (steps x 220) (n+332) false
    steps x 6 (n+16)=o.test ∧ steps x 220 (n+332)=(!(o.test && d)) ∧
    steps y 214 (n+332)=(!d) ∧
    Done (steps x (ticks o)) (n+rays o) (result o d i) s ∧
    Done (steps y (ticks o-6)) (n+rays o) (if d then o.write else o.add) s ∧
    Done (steps z (ticks o-220)) (n+rays o) o.write s := by
  obtain ⟨g,b,p⟩ := both hn h e
  obtain ⟨f,q,r⟩ := consume hn h e
  refine ⟨g,b,p,?_,?_,?_⟩
  · rw [ticks,steps_add,rays,←Nat.add_assoc]
    exact finish (by omega) f
  · rw [show ticks o-6=270+(Words.duration (o.write+o.add)+240) by unfold ticks;omega,
      steps_add,rays,←Nat.add_assoc]
    exact finish (o:=o) (a:=true) (i:=0) (d:=d) (by omega) q
  · rw [show ticks o-220=56+(Words.duration (o.write+o.add)+240) by unfold ticks;omega,
      steps_add,rays,←Nat.add_assoc]
    exact finish (o:=o) (a:=true) (i:=0) (d:=true) (by omega) r

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade

end Rule30.Grid.Revisit.Visit
