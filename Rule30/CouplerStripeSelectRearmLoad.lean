import Rule30.CouplerStripeSelectRearmRecover
import Rule30.CouplerStripeSelectRearmPhase

/-! The inverse compiler loads the western field independently
of the initial address. The finite program at and east of the
origin remains exactly the original short encoding. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (Agree)
open Switch.Register (right Shared)
open Code (Entry Has)

def target (f : Bool) (ys : List Entry) : Row := fun j =>
  if j<0 then wall f j else right (Code.tape ys) (Code.elapsed ys) j

def passive (f : Bool) (ys : List Entry) :=
  Code.rewind (target f ys) (Code.size ys) (Code.elapsed ys)

def field (f : Bool) (ys : List Entry) (b : Bool) : Row := fun j =>
  if j<0 then passive f ys j else Code.seed ys b j

theorem blank (ys : List Entry) : Shared (Code.size ys) (Code.tape ys) blanks := by
  cases ys with
  | nil => intro j _;rfl
  | cons a xs =>
    intro j l
    rw [Code.grow] at l
    have e := large a.1
    have k := Code.still (Code.padBlank (Code.tape xs) (Code.size xs) a.2)
      (delay a.1)
    exact k j (by unfold port at l;omega)

theorem closed (f : Bool) (ys : List Entry) : Shared (Code.size ys) (target f ys) blanks := by
  intro j l
  have z := Code.bound ys
  rw [target,if_neg (by omega),(blank ys).after _ _ l,fixed]

theorem toGoal (f : Bool) (ys : List Entry) :
    right (passive f ys) (Code.elapsed ys)=target f ys :=
  Code.restore (closed _ _) _

theorem intact (f : Bool) (ys : List Entry) : Shared 0 (passive f ys) (Code.tape ys) := by
  apply Code.recover (a:=Code.size ys) (Code.elapsed ys)
  · intro j l
    rw [passive,Code.still (closed f ys) _ _ l,blank ys _ l]
  intro j l
  rw [toGoal,target,if_neg (by omega)]

theorem ready (f : Bool) (ys : List Entry) (b : Bool) : Has (field f ys b) ys b := by
  constructor
  · intro j l u
    rw [field,if_neg (by omega),(Code.start ys b).same _ l u]
  have z := Code.bound ys
  have g := (Code.start ys b).command
  rw [Command,field,if_neg (by omega),field,if_neg (by omega)]
  exact g

theorem prior (f : Bool) (ys : List Entry) (b : Bool) :
    Agree (Code.size ys-1) (field f ys b) (passive f ys) := by
  intro j l
  by_cases u : j<0
  · rw [field,if_pos u]
  rw [(ready f ys b).same _ (by omega) (by omega),intact f ys _ (by omega)]

theorem armed (f : Bool) (ys : List Entry) (b : Bool) :
    Armed (right (field f ys b) (Code.elapsed ys)) f (Code.value ys b) := by
  constructor
  · intro j l
    have h := (prior f ys b).after (Code.elapsed ys) (j+2*↑(Code.elapsed ys))
      (by unfold Code.size;omega)
    rw [←Switch.Register.west,←Switch.Register.west,toGoal,target,if_pos (by omega)] at h
    exact h
  have e := Code.run (x:=field f ys b) ys [] b (by rw [List.append_nil];exact ready f ys b)
  exact e.command

end Rule30.WriteChain.Select.Rearm
