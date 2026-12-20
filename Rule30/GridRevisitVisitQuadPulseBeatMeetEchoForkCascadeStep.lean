import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeTap

/-!
The second gate is consumed on the same run. The two handoffs erase both consumed plates, retaining the full remainder of the tape for each branch and for either causal check.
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

variable {x s : Tape} {n i : Nat} {u v d a : Bool}

theorem Tap.relay (hn : 2≤n) (g : Running x n i true) (e : drop x n=Tap.mount s) :
    Running (steps x 60) (n+96) i true ∧ drop (steps x 60) (n+96)=s := by
  have b : drop (steps x (12*i)) n=prefixTape Tap.plate (fillTrace (stack i) (reserve 5 s)) := by
    rw [Repeat.before,show trace _ _ _=stack i from g.pulses,e,Tap.mount,shiftStock]
  obtain ⟨p,y⟩ := packet Tap.pass hn g.mark b
  have r : Running x (n+Field.width Tap.plate) (5+i) true := by
    rw [Nat.add_comm 5 i]
    constructor
    · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
        show trace _ _ _=_ from p,Field.across g.pulses b,Nat.add_comm i 5,append_train]
    rw [Nat.mul_add,steps_add];exact y
  rw [show Field.width Tap.plate=96 by rfl] at r
  have f : trace (steps x 60) (n+96) 60=stack 5 := r.pulses.split.1
  have t : drop x (n+96)=reserve 5 s := Field.endStock (w:=Tap.plate) e
  exact ⟨r.delay,by rw [Repeat.before,f,t,reserve,Repeat.packed]⟩

theorem Tap.normal (hn : 2≤n) (g : Running x n (if a then 0 else i) (!(a && d)))
    (e : drop x n=Tap.mount s) :
    Running (steps x 60) (n+96) (if a then 0 else i) (!(a && d)) ∧
    drop (steps x 60) (n+96)=s := by
  cases a with
  | false => exact Tap.relay hn g e
  | true =>
    cases d with
    | false => exact Tap.relay hn g e
    | true =>
      have l : steps x 4 (n-2)=false := pin hn g
      have r : RingScan.replace (steps x 4) (n-2) false=steps x 4 := by
        funext j
        rw [RingScan.replace]
        split
        · subst j;exact l.symm
        rfl
      have t := Tap.overwrite hn g e
      dsimp only at t
      rw [r,←steps_add] at t
      exact t

def join (u v d : Bool) (s : Tape) := load u v d (Tap.mount s)

def Live (x : Tape) (n i : Nat) (g : Bool) (s : Tape) := Running x n i g ∧ drop x n=s

theorem consume (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (e : drop x n=join u v d s) :
    let t := steps x 6
    let y := RingScan.replace t (n+16) true
    let z := RingScan.replace (steps x 220) (n+332) false
    Live (steps x 276) (n+430) (if fire u v then 0 else i) (!(fire u v && d)) s ∧
    Live (steps y 270) (n+430) 0 (!d) s ∧
    Live (steps z 56) (n+430) 0 false s := by
  obtain ⟨_,g,r⟩ := route hn h e
  obtain ⟨a,b⟩ := manual hn (lead h) e
  rw [show n+430=n+334+96 by omega]
  refine ⟨?_,?_,?_⟩
  · rw [show 276=216+60 by rfl,steps_add]
    exact Tap.normal (by omega) g r
  · rw [show 270=210+60 by rfl,steps_add]
    exact Tap.normal (a:=true) (i:=0) (d:=d) (by omega) a b
  have q := Tap.overwrite (by omega) g r
  dsimp only at q
  rw [←steps_add,show n+334-2=n+332 by omega] at q
  exact q

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade

end Rule30.Grid.Revisit.Visit
