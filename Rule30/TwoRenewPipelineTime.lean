import Rule30.TwoRenewPipelinePersist

/-!
Locate a first-result edit on the original orbit. All later
comparisons use the same absolute dates and coordinates.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Word)
open Feedback.Five Feedback Recurrent

def turnAt (base k : Nat) := base+4+8*k
def tick (t : Nat) := 13*t+3
def site (t : Nat) : Int := 2-6*t
def changeAt (x : Row) (t : Nat) := toggle (run x (tick t)) (site t)

def afterEdit (x : Row) (t target : Nat) : Row := fun j =>
  run (changeAt x t) (13*target-tick t) (j-6*target)

theorem one (x : Row) (t : Nat) (j : Int) :
    changeAt x t j≠run x (tick t) j ↔ j=site t := toggle_one _ _ _

theorem pin (x : Row) (t : Nat) :
    run x (tick t) (site t)=run (frame x t) 3 2 := by
  unfold frame tick site
  rw [translate,run_add]

theorem tap (x : Row) (t : Nat) :
    flip (frame x t)=fun j => changeAt x t (j-6*t) := by
  funext j
  unfold flip changeAt frame tick site
  rw [toggle,toggle,translate,run_add]
  split <;> split <;> first | rfl | omega

theorem restart (x : Row) (t : Nat) :
    resume (frame x t)=afterEdit x t (t+8) := by
  funext j
  rw [resume,tap,translate,afterEdit,show 13*(t+8)-tick t=101 by unfold tick;omega]
  congr 1
  omega

theorem continues (x : Row) {t a : Nat} (p : t<a) (b : Nat) :
    frame (afterEdit x t a) b=afterEdit x t (a+b) := by
  funext j
  unfold afterEdit frame
  rw [translate,←run_add]
  unfold tick
  congr 1 <;> omega

theorem placeAt (x : Row) (base k : Nat) :
    place (frame (frame x base) 4) k=frame x (turnAt base k) := by
  rw [place,turnAt,frame_add,frame_add]

theorem handoff (x : Row) (base k n : Nat) :
    frame (revisedView (frame x base) k n).post 2=
      afterEdit x (turnAt base k) (base+(14+8*(k+(n+1)))) := by
  dsimp only [revisedView]
  rw [placeAt,restart,continues _ (by omega),continues _ (by omega)]
  apply congrArg (afterEdit x (turnAt base k))
  unfold turnAt
  omega

def mark (f : Nat → Job) (i k : Nat) := turnAt ((stream f).clock i) k

theorem date {f : Nat → Job} {i : Nat} {u v : Word} {d : Bool}
    (a : (f i).arg.high=u++d::v) :
    (stream f).clock (i+1)=(stream f).clock i+(14+8*(u.length+(v.length+1))) := by
  rw [Device.Stream.clock]
  change (stream f).clock i+(f i).block.cost=_
  rw [Job.cost,a,List.length_append,List.length_cons]

theorem Ready.edited_next {f : Nat → Job} {i : Nat} {x : Row} {u v : Word} {c d : Bool}
    (h : Ready f i (frame x ((stream f).clock i)) c) (a : (f i).arg.high=u++d::v) :
    let z := revisedView (frame x ((stream f).clock i)) u.length v.length
    Ready f (i+1) (afterEdit x (mark f i u.length) ((stream f).clock (i+1)))
      (follow (f i).policy z) := by
  rw [date a,mark,←handoff]
  exact (h.revised a).2

end Rule30.Two.Renewal.Pipeline
