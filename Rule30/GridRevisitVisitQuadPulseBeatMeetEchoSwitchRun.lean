import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoSwitchRoutes

/-!
Unedited field response for both kinds of data. At a positive count the sole set bit triggers the same return on a pending Q pulse or on its terminal M1. At zero a distinct ordinary marker enters the three-state recoder.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch
open Twin.Stage

variable {x s : Tape} {n i : Nat}

private theorem single {u v : Trace} {w l : Nat} (hn : 2≤n) (a : Future x n u)
    (r : Window x n (l+2) w.testBit) (j : 4≤u.length)
    (e : examine l w [] u v=true) : Future x (n+(l+2)) v := by
  rw [past_irrelevant j _ _ _ (trace x n 4)] at e
  exact examine_ok hn r rfl a e

private theorem contact (hn : 2≤n) (r : Window x n 20 (head true).testBit)
    (a : Running x n i true) : Future x (n+20) ((stack 1).reverse++pass) := by
  cases i with
  | zero =>
    have h : Future x n (Field.register true) := a.mark.future
    exact single (l:=18) hn h r (by decide) (by decide +kernel)
  | succ i =>
    rw [Nat.add_comm i 1] at a
    have h := a.pulses.split.1.future
    exact single (l:=18) hn h r (by decide) (by decide +kernel)

theorem positive (hn : 2≤n) (a : Running x n i true) (d : drop x n=data true s) :
    Future (steps x 192) (n+354) ((stack 4).reverse++fence) ∧ drop (steps x 192) (n+354)=s := by
  obtain ⟨r,b⟩ := Stage.unpack (w:=(head true).testBit) (l:=20) (s:=prefixTape Clamp.body (reserve 16 s)) d
  obtain ⟨g,h⟩ := Live.split (contact hn r a)
  have q : drop (steps x 12) (n+20)=prefixTape Clamp.body (reserve 15 s) := by
    rw [Repeat.before,show trace (steps x 12) (n+20) 12=stack 1 from g,b,
      shiftStock,show 16=15+1 by rfl,Clamp.release]
  obtain ⟨u,t⟩ := packet pass_ok (by omega : 2≤n+20)
    (show Mark (steps x 12) (n+20) pass from ⟨h⟩) q
  rw [Clamp.span,show 19=15+4 by rfl] at u t
  obtain ⟨j,p⟩ := u.split
  rw [show 192=12+180 by rfl,steps_add,show n+354=n+20+334 by omega]
  refine ⟨p.future.join ?_,?_⟩
  · rw [List.length_reverse,stack,Field.train_size,←steps_add,←Nat.mul_add]
    exact t.future
  have e : drop (steps x 12) (n+20+334)=reserve 15 s := Field.endStock q
  rw [Repeat.before,show trace _ _ 180=stack 15 from j,e,reserve,Repeat.packed]

theorem zero (hn : 2≤n) (a : Running x n 0 false) (d : drop x n=crossed s) :
    Future (steps x 192) (n+354) omega3 ∧ drop (steps x 192) (n+354)=s := by
  rw [crossed] at d
  obtain ⟨r₁,d₁⟩ := Stage.unpack d
  obtain ⟨r₂,d₂⟩ := Stage.unpack d₁
  obtain ⟨r₃,d₃⟩ := Stage.unpack d₂
  have f₀ : Future x n (Field.register false) := a.mark.future
  have f₁ : Future x (n+20) (digits "1220") :=
    single (l:=18) hn f₀ r₁ (by decide) (by decide +kernel)
  have f₂ : Future x (n+20+20) (digits "0202") :=
    single (l:=18) (by omega) f₁ r₂ (by decide) (by decide +kernel)
  have f₃ : Future x (n+20+20+14) returning :=
    single (l:=12) (by omega) f₂ r₃ (by decide) (by decide +kernel)
  obtain ⟨p,g⟩ := packet returning_ok (by omega) ⟨f₃⟩ d₃
  have l : Field.width body=300 := rfl
  rw [l] at p g
  have e : drop x (n+20+20+14+300)=reserve 16 s := Field.endStock d₃
  rw [show n+354=n+20+20+14+300 by omega]
  refine ⟨g.future,?_⟩
  rw [Repeat.before,show trace (steps x 192) _ 192=stack 16 from p,e,reserve,Repeat.packed]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch

end Rule30.Grid.Revisit.Visit
