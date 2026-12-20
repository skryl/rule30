import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkCascade

/-!
The first six-tick gate reaches a second independent operand. If the first gate is false the entire count and the high marker pass together. If true the fresh operand decides which marker accompanies a cleared count.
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

def load (u v d : Bool) (s : Tape) :=
  Header.load u v (prefixTape (path d) (reserve 18 s))

variable {x s : Tape} {n i : Nat} {u v d a : Bool}

theorem manual (hn : 2≤n) (h : Future x n (head a)) (e : drop x n=load u v d s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Running (steps y 210) (n+334) 0 (!d) ∧ drop (steps y 210) (n+334)=s := by
  let y := RingScan.replace (steps x 6) (n+16) true
  obtain ⟨q,f⟩ := Header.issue hn h e
  rw [shiftStock,show 18=17+1 by rfl,Clamp.release] at f
  obtain ⟨g,l⟩ := packet (issue d) (by omega) ⟨q⟩ f
  have z := Field.endStock f
  rw [size] at g l z
  change Running (steps y 210) (n+334) 0 (!d) ∧ drop (steps y 210) (n+334)=s
  rw [show 210=6+204 by rfl,steps_add,show n+334=n+34+300 by omega]
  refine ⟨⟨rfl,l⟩,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 17 from g,z,reserve,Repeat.packed]

theorem thru (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (e : drop x n=load false true d s) :
    Running (steps x 216) (n+334) i true ∧ drop (steps x 216) (n+334)=s := by
  let w := [true,false]++path d
  have sz : Field.width w=334 := by cases d <;> rfl
  change drop x n=prefixTape w (reserve 18 s) at e
  obtain ⟨p,z⟩ := Live.split h
  rw [Fifteen.At,stack,Field.train_size] at p
  rw [stack,Field.train_size] at z
  have t : drop (steps x (12*i)) n=prefixTape w (fillTrace (stack i) (reserve 18 s)) := by
    rw [Repeat.before,p,e];exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (pass d) hn ⟨z⟩ t
  have f : Running x (n+Field.width w) (18+i) true := by
    rw [Nat.add_comm 18 i]
    constructor
    · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
        show trace _ _ _=_ from g,Field.across p t,Nat.add_comm i 18,append_train]
    rw [Nat.mul_add,steps_add];exact y
  rw [sz] at f
  have b : trace (steps x 216) (n+334) 216=stack 18 := f.pulses.split.1
  have j := Field.endStock e
  rw [sz] at j
  exact ⟨f.delay,by rw [Repeat.before,b,j,reserve,Repeat.packed]⟩

theorem route (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (e : drop x n=load u v d s) :
    steps x 6 (n+16)=fire u v ∧
    Running (steps x 216) (n+334) (if fire u v then 0 else i) (!(fire u v && d)) ∧
    drop (steps x 216) (n+334)=s := by
  have g := Header.gate hn (lead h) e
  refine ⟨g,?_⟩
  cases a : fire u v with
  | false =>
    cases u <;> cases v <;> first | contradiction | exact thru hn h e
  | true =>
    have b : RingScan.replace (steps x 6) (n+16) true=steps x 6 := by
      funext j
      rw [RingScan.replace]
      split
      · subst j;exact (g.trans a).symm
      rfl
    have r := manual hn (lead h) e
    dsimp only at r
    rw [b,←steps_add] at r
    exact r

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade

end Rule30.Grid.Revisit.Visit
