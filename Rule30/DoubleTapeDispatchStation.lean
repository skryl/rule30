import Rule30.DoubleTapeDispatchLeg

/-! Both returning carries use physical site zero. A single change
at site zero during either carry keeps the installed instructions
and reverses the command at the next leg. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
open Ruler
open Routing.Op (LeftEq)
open Two.Feedback.Five
set_option Elab.async false

def circuit := Guarded.block (tile false) [tile true]
def material := Guarded.tape (fun _ => circuit) 0
def tape (c : Bool) := if c then leg true material else material
def view (x : Row) (c : Bool) := shift x (center c)
def At (x : Row) (c q : Bool) := Loop.Reached (view x c) (tape c) q
def switch (x : Row) := flip (run x 1211) 0

variable {x : Row} {c q : Bool}

theorem tape.supply (c : Bool) : LeftEq (tape c) (leg c (tape (!c))) := by
  cases c with
  | false =>
    have e := Guarded.supply (fun _ => circuit) 0
    rw [Guarded.repeated (i:=0) (k:=1) (fun _ _ => rfl)] at e
    exact e
  | true => exact fun _ _ => rfl

theorem view.run (x : Row) (c : Bool) (t : Nat) :
    Rule30.run (view x c) t=view (Rule30.run x t) c := by
  funext i
  rw [view,view,readFrame,move,shift,shift,readFrame]
  congr 1
  omega

theorem arrival.view (x : Row) (c : Bool) :
    arrival (view x c) c=Ring.view (run x (duration c)) (!c) := by
  rw [arrival,Ring.view,Loop.moved,location]
  rfl

private theorem flipView (x : Row) (c : Bool) :
    flip (view x c) (-center c)=view (flip x 0) c := by
  funext i
  simp only [view,shift,flip,Direction.Cascade.force]
  rw [show -center c+center c=0 by omega]
  split <;> split <;> first | rfl | omega

theorem alternate.view (x : Row) (c : Bool) :
    alternate (view x c) c=Ring.view (run (switch x) (duration c-1211)) (!c) := by
  have e : flip (run (Ring.view x c) 1211) (-center c)=Ring.view (switch x) c := by
    rw [view.run,switch,flipView]
  have v := Loop.lengths c
  rw [alternate,resumeAt,modified,contact.edit,e,Guarded.after_after,Loop.moved,view.run]
  rw [show Loop.ticks c-35+(wait c+11946)=duration c-1211 by unfold duration;omega]
  funext i
  rw [shift,Ring.view,shift,Ring.view,shift]
  have l := location c
  apply congrArg
  unfold duration distance at *
  omega

theorem At.step (h : At x c q) :
    Gate (view x c) c ∧ At (run x (duration c)) (!c) (q ^^ c) ∧
    At (run (switch x) (duration c-1211)) (!c) (!(q ^^ c)) := by
  obtain ⟨a,b,d⟩ := leg.send (h.1.trans (tape.supply c)) h.2.2
  rw [h.2.1,arrival.view] at b
  rw [h.2.1,alternate.view] at d
  exact ⟨a,b,d⟩

theorem At.read (h : At x c q) :
    count (view x c)=c.toNat+2*q.toNat ∧
    run x 1211 0=(!(q ^^ c)) ∧ written (view x c)=(run x 1211 0 && c) := by
  obtain ⟨a,b,d⟩ := h.step.1.value
  rw [zbit,view.run,view,shift,show -center c+center c=0 by omega,h.2.1] at b
  rw [count,a,h.2.1,b,d,h.2.1]
  cases c <;> cases q <;> decide

theorem switch.single (x : Row) :
    switch x 0=(!run x 1211 0) ∧ ∀ i≠0, switch x i=run x 1211 i := by
  simp only [switch,flip,Direction.Cascade.force,if_pos rfl]
  exact ⟨rfl,fun _ ne => if_neg ne⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
