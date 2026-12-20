import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeOp

/-!
An ordinary Rule 30 orbit contains both generated controls and the selected count. The two alternate orbits change just one control site each.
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
open Three (western)
open Ruler (frame)

variable {x : Row} {s p : Tape} {w n m i : Nat} {o : Op} {d : Bool}

private theorem showDone (e : View p x n m) (b : 2≤w) (l : m+96*i+52≤n)
    (h : Done p (n+w) i s) : Output x w i s := by
  refine ⟨(e.history b ?_).mp h.1,(e.tail (by omega)).symm.trans h.2⟩
  rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
  omega

private theorem peek (e : View p x n m) (l : m≤n+w) :
    western x w=p (n+w) := (congrFun (e.tail l) 0).symm

theorem read (e : 2≤w) (a : Reset.Stored x w (4*i))
    (t : drop (western x) w=slot o d s) :
    let y := force (frame x 6) (w+16) true
    let z := force (frame x 220) (w+332) false
    western (frame x 6) (w+16)=o.test ∧
    western (frame x 220) (w+332)=(!(o.test && d)) ∧
    western (frame y 214) (w+332)=(!d) ∧
    Output (frame x (ticks o)) (w+rays o) (result o d i) s ∧
    Output (frame y (ticks o-6)) (w+rays o) (if d then o.write else o.add) s ∧
    Output (frame z (ticks o-220)) (w+rays o) o.write s := by
  let g := if d then o.write else o.add
  let n := 2*ticks o+96*(i+result o d i+o.write+g)+500
  have v := view x n
  have b := (v.history e (u:=(stack (4*i)).reverse++fence)
    (by rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
        unfold n;omega)).mpr a
  have q := (v.tail (by omega : 0≤n+w)).trans t
  have r := execute (by omega) b q
  dsimp only at r
  rw [Nat.add_assoc n w 16,Nat.add_assoc n w 332,Nat.add_assoc n w (rays o)] at r
  obtain ⟨f,h,j,k,l,c⟩ := r
  have y := (v.advance 6).edit (w+16) true
  have z := (v.advance 220).edit (w+332) false
  exact ⟨(peek (v.advance 6) (by unfold n;omega)).trans f,
    (peek (v.advance 220) (by unfold n;omega)).trans h,
    (peek (y.advance 214) (by unfold n;omega)).trans j,
    showDone (v.advance (ticks o)) (by omega) (by unfold n;omega) k,
    showDone (y.advance (ticks o-6)) (by omega) (by unfold n g;omega) l,
    showDone (z.advance (ticks o-220)) (by omega) (by unfold n;omega) c⟩

def input (h : Nat) (o : Op) (d : Bool) (s : Tape) := Loop.install h (slot o d s)

theorem installed (h : Nat) (o : Op) (d : Bool) (s : Tape) :
    let x := input h o d s
    let y := force (frame x 6) 52 true
    let z := force (frame x 220) 368 false
    Rule30.run x 6 (-46)=o.test ∧
    Rule30.run x 220 (-148)=(!(o.test && d)) ∧
    Rule30.run y 214 (-154)=(!d) ∧
    Output (frame x (ticks o)) (36+rays o) (result o d (2*h)) s ∧
    Output (frame y (ticks o-6)) (36+rays o) (if d then o.write else o.add) s ∧
    Output (frame z (ticks o-220)) (36+rays o) o.write s := by
  have p := Loop.ready h (slot o d s)
  have q : Reset.Stored (input h o d s) 36 (4*(2*h)) := by
    rw [show 4*(2*h)=8*h by omega]
    exact p.live
  exact read p.space q p.payload

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade

end Rule30.Grid.Revisit.Visit
