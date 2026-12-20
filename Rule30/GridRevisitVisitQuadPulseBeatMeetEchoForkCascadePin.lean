import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeRun

/-!
A raw cell reports the generated interaction, even with an arbitrary number of pulses preceding the marker. Changing only the earlier gate forces the later bit to the complement of the fresh datum.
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

theorem pin (hn : 2≤n) (g : Running x n i a) :
    steps x 4 (n-2)=(decide (0<i) || a) := by
  have h : state (push (steps x 4)) n=if decide (0<i) || a then warm else cold := by
    cases i with
    | zero =>
      have q := g.mark.future
      cases a <;> exact sample q (t:=4) (by decide)
    | succ i =>
      have q := g.pulses
      rw [Nat.add_comm] at q
      rw [decide_eq_true (by omega : 0<i+1)]
      exact sample q.split.1.future (t:=4) (by decide)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm,Growth.decode] at h
  rw [show 2+j-2=j by omega]
  unfold Growth.triple at h
  cases b : steps x 4 j <;> cases c : steps x 4 (j+1) <;>
    cases l : (decide (0<i) || a) <;> simp [b,c,l] at h ⊢

theorem both (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (e : drop x n=load u v d s) :
    let t := steps x 6
    let y := RingScan.replace t (n+16) true
    t (n+16)=fire u v ∧ steps x 220 (n+332)=(!(fire u v && d)) ∧
    steps y 214 (n+332)=(!d) := by
  obtain ⟨g,p,_⟩ := route hn h e
  have a := pin (by omega) p
  have b := pin (by omega) (manual hn (lead h) e).1
  rw [←steps_add,show n+334-2=n+332 by omega] at a b
  refine ⟨g,?_,b⟩
  rw [show 220=216+4 by rfl,a]
  cases fire u v <;> simp

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork.Cascade

end Rule30.Grid.Revisit.Visit
