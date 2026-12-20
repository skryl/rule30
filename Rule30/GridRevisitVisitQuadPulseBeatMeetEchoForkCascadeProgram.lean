import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeRow

/-!
An arbitrary list of two-stage operations shares one continuous orbit and an unmodified continuation.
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
open Three (western)
open Ruler (frame)

abbrev Command := Op × Bool
def pack : List Command → Tape → Tape
  | [],s => s
  | (o,d)::v,s => slot o d (pack v s)
def time : List Command → Nat
  | [] => 0
  | (o,_)::v => ticks o+time v
def span : List Command → Nat
  | [] => 0
  | (o,_)::v => rays o+span v
def eval : List Command → Nat → Nat
  | [],i => i
  | (o,d)::v,i => eval v (result o d i)

variable {x : Row} {s : Tape} {w i : Nat} {v : List Command}

theorem runList (e : 2≤w) (h : Output x w i (pack v s)) :
    Output (frame x (time v)) (w+span v) (eval v i) s := by
  induction v generalizing x i w with
  | nil => rw [time,Ruler.origin];exact h
  | cons a v ih =>
    rcases a with ⟨o,d⟩
    rw [pack] at h
    rw [time,span,eval,Ruler.add,←Nat.add_assoc]
    exact ih (by omega) (read e h.1 h.2).2.2.2.1

theorem program (h : Nat) (v : List Command) (s : Tape) :
    Output (frame (Loop.install h (pack v s)) (time v)) (36+span v) (eval v (2*h)) s := by
  have p := Loop.ready h (pack v s)
  apply runList p.space
  exact ⟨by rw [show 4*(2*h)=8*h by omega];exact p.live,p.payload⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade

end Rule30.Grid.Revisit.Visit
