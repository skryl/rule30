import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkOp

/-!
Ordinary-row operation on an unbounded count. The data wires, the six-tick computed control, the selected arithmetic output and the entire unconsumed suffix share a single orbit.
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
open Three (western)
open Ruler (frame)
open Twin.Stage

variable {x : Row} {s : Tape} {w i h : Nat} {o : Op}

def Output (x : Row) (w i : Nat) (s : Tape) :=
  Reset.Stored x w (4*i) ∧ drop (western x) w=s

def input (h : Nat) (o : Op) (s : Tape) := Loop.install h (o.slot s)

theorem read (e : 2≤w) (a : Reset.Stored x w (4*i)) (d : drop (western x) w=o.slot s) :
    western x (w+6)=o.u ∧ western x (w+8)=o.v ∧
    western (frame x 6) (w+16)=o.test ∧
    Output (frame x o.ticks) (w+o.rays) (o.next i) s ∧
    Output (frame (force (frame x 6) (w+16) true) (o.ticks-6)) (w+o.rays) o.write s := by
  let n := 2*o.ticks+96*(i+o.next i+o.write)+100
  have v := view x n
  have b := (v.history e (u:=(stack (4*i)).reverse++fence)
    (by rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
        unfold n;omega)).mpr a
  have q := (v.tail (by omega : 0≤n+w)).trans d
  obtain ⟨p,r⟩ := pins (u:=o.u) (v:=o.v) (s:=o.rewards s) d
  obtain ⟨g,f,t⟩ := Op.step (by omega) b q
  obtain ⟨l,z⟩ := Op.forced (by omega) b q
  rw [Nat.add_assoc] at g f t
  rw [Nat.add_assoc n w 16,Nat.add_assoc n w o.rays] at l z
  have u := ((v.advance 6).edit (w+16) true).advance (o.ticks-6)
  have len (j : Nat) : ((stack (4*j)).reverse++fence).length=48*j+26 := by
    rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
    omega
  refine ⟨p,r,?_,⟨?_,?_⟩,?_,?_⟩
  · change drop (western (frame x 6)) (w+16) 0=_
    rw [←(v.advance 6).tail (by unfold n;omega)]
    exact g
  · exact ((v.advance o.ticks).history (by omega) (by rw [len];unfold n;omega)).mp f
  · exact ((v.advance o.ticks).tail (by unfold n;omega)).symm.trans t
  · exact (u.history (by omega) (by rw [len];unfold n;omega)).mp l
  · exact (u.tail (by unfold n;omega)).symm.trans z

theorem installed (h : Nat) (o : Op) (s : Tape) :
    let x := input h o s
    x (-42)=o.u ∧ x (-44)=o.v ∧ Rule30.run x 6 (-46)=o.test ∧
    Output (frame x o.ticks) (36+o.rays) (o.next (2*h)) s ∧
    Output (frame (force (frame x 6) 52 true) (o.ticks-6)) (36+o.rays) o.write s := by
  have p := Loop.ready h (o.slot s)
  have q : Reset.Stored (input h o s) 36 (4*(2*h)) := by
    rw [show 4*(2*h)=8*h by omega]
    exact p.live
  exact read p.space q p.payload

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
