import Rule30.TwoFiveDevice

/-!
Binary signed unit updates with one independent literal per place.
The low bit separates carries from borrows and records whether the
tentative zero output can still survive. Higher bits need four states.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control Packet Routing.Op
open Rule30.Plan.Packed (join)
set_option Elab.async false

inductive Mode where
  | inc
  | dec
  | blank
  | done
deriving DecidableEq, Repr

def label : Mode → State
  | .inc => 2
  | .dec => 0
  | .blank => 3
  | .done => 4

def sign (c : Bool) : State := if c then 4 else 0
def initial (c d : Bool) : Mode :=
  if c then if d then .blank else .dec
  else if d then .inc else .done

def advance (d : Bool) : Mode → Mode
  | .inc => if d then .inc else .done
  | .dec => if d then .done else .dec
  | .blank => if d then .done else .blank
  | .done => .done

def active : Mode → Bool
  | .inc | .dec => true
  | _ => false

def code (low d : Bool) := (if low then 120128 else 165245)+262144*d.toNat

def rest (low : Bool) :=
  if low then [140453,140453] else [140453,131331,140453,140453,140453,140453]

def codes (low d : Bool) := code low d::rest low

def response (low d : Bool) (s : State) : State :=
  [[0,0,4,3,4],
   [4,2,2,4,4],
   [4,4,2,4,0],
   [2,2,3,3,3]][2*low.toNat+d.toNat]![s.val]!

private def plans (low d : Bool) (s : State) : Dense.Steps :=
  [[(9,"13333"),(12,"13333"),(13,"33133"),(14,"33133"),(15,"31333"),(18,"31333"),(19,"13333")],
   [(7,"13333"),(8,"31333"),(8,"13333"),(10,"31333"),(8,"13333"),(8,"13333"),(10,"31333")],
   [(9,"13333"),(7,"13333"),(9,"31333"),(10,"33313"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(9,"13333"),(8,"13333"),(10,"31333"),(7,"13333"),(6,"31333"),(9,"31333"),(8,"13333")],
   [(12,"31333"),(16,"13333"),(19,"13333"),(20,"13333"),(21,"13333"),(24,"31333"),(23,"13333")],
   [(11,"33313"),(12,"33133"),(14,"33313"),(18,"31333"),(18,"13333"),(20,"33313"),(19,"13333")],
   [(10,"13333"),(12,"13333"),(12,"31333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333")],
   [(9,"13333"),(8,"13333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313"),(12,"13333")],
   [(7,"13333"),(6,"13333"),(9,"31333"),(10,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(9,"31333"),(10,"13333"),(12,"13333"),(10,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(9,"33133"),(8,"13333"),(8,"13333")],
   [(9,"13333"),(8,"13333"),(8,"13333")],
   [(9,"13333"),(10,"13333"),(12,"13333")],
   [(9,"13333"),(8,"13333"),(8,"13333")],
   [(11,"31333"),(14,"13333"),(16,"31333")],
   [(10,"13333"),(13,"31333"),(13,"31333")],
   [(7,"13333"),(6,"13333"),(9,"31333")],
   [(9,"13333"),(8,"13333"),(8,"13333")],
   [(8,"13333"),(8,"13333"),(8,"13333")],
   [(12,"31333"),(13,"13333"),(15,"33313")]][10*low.toNat+5*d.toNat+s.val]!

theorem safe (low d : Bool) : (codes low d).all Dense.safe=true := by
  decide +revert +kernel

set_option maxHeartbeats 12000000 in
private theorem checked (low d : Bool) (s : State) :
    Five.check (response low d s) (codes low d) (plans low d s) 8 (packet s)=true := by
  decide +revert +kernel

def gate (low d : Bool) : Device where
  tape := codes low d
  action := response low d
  safe := safe low d
  run := by
    intro x y s h
    exact Five.run_all (qs:=codes low d) (ps:=plans low d s) (s:=response low d s)
      (safe _ _) h.base h.data (checked _ _ s)

theorem low_step (c d : Bool) :
    (gate true d).action (sign c)=label (initial c d) := by decide +revert +kernel

theorem high_step (d : Bool) (m : Mode) :
    (gate false d).action (label m)=label (advance d m) := by
  cases m <;> decide +revert +kernel

def relay : Device where
  tape := [18630,140453]
  action s := [4,0,4,4,0][s.val]!
  safe := by decide +kernel
  run := by
    intro x y s h
    let plan : State → Dense.Steps := fun a =>
      [[(9,"33133"),(8,"13333")],
       [(8,"13333"),(8,"33313")],
       [(9,"33313"),(10,"13333")],
       [(9,"13333"),(10,"13333")],
       [(9,"31333"),(10,"13333")]][a.val]!
    have ok : Five.check ([4,0,4,4,0][s.val]!) [18630,140453] (plan s) 8
        (packet s)=true := by clear h x y;revert s;decide +kernel
    exact Five.run_all (by decide +kernel) h.base h.data ok

end Rule30.Two.Renewal.Binary
