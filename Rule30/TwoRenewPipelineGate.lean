import Rule30.TwoRenewBinaryRegister

/-!
One binary signed unit update followed by DECJZ. The first
result bit is an argument of the next Rule 30 update. Four
packet states suffice for both concurrent carry chains.
-/
namespace Rule30.Two.Renewal.Pipeline
open Feedback.Five Feedback Recurrent Control Packet Routing.Op
open Binary (Mode advance initial active)
set_option Elab.async false

def label : Mode → State
  | .inc => 2
  | .dec => 0
  | .blank => 4
  | .done => 3

def sign (c : Bool) : State := if c then 1 else 2

def spill : Mode → Bool
  | .inc | .blank => true
  | _ => false

def code (low d : Bool) := (if low then 31801 else 170986)+262144*d.toNat

def rest (low : Bool) :=
  if low then [140453,26987,140453]
  else [434273,436649,140453,140453,140453,140453,140453]

def codes (low d : Bool) := code low d::rest low
def response (low d : Bool) (s : State) : State :=
  [[0,0,3,3,4],
   [3,4,2,3,3],
   [0,0,3,3,3],
   [0,4,2,2,2]][2*low.toNat+d.toNat]![s.val]!

private def plans (low d : Bool) (s : State) : Dense.Steps :=
  [[(7,"13333"),(10,"13333"),(11,"31333"),(13,"33313"),(13,"31333"),(15,"33313"),(18,"31333"),(19,"13333")],
   [(8,"13333"),(10,"13333"),(11,"31333"),(13,"33313"),(13,"31333"),(15,"33313"),(18,"31333"),(19,"13333")],
   [(8,"13333"),(7,"13333"),(10,"33331"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(9,"33331"),(11,"13333"),(11,"13333"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(11,"31333"),(11,"13333"),(8,"13333"),(10,"33133"),(11,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(10,"33313"),(12,"33133"),(11,"33133"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(10,"13333"),(10,"13333"),(8,"13333"),(10,"33133"),(11,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(10,"13333"),(10,"1133131"),(10,"31333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313"),(12,"13333")],
   [(9,"13333"),(7,"13333"),(10,"33331"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(11,"33331"),(14,"31333"),(13,"33331"),(15,"31333"),(16,"13333"),(15,"13333"),(15,"13333"),(12,"13333")],
   [(8,"33133"),(8,"13333"),(8,"13333"),(10,"31333")],
   [(11,"13333"),(12,"13333"),(11,"31333"),(13,"13333")],
   [(10,"13333"),(10,"13333"),(9,"13333"),(8,"13333")],
   [(8,"13333"),(9,"13333"),(9,"13333"),(8,"13333")],
   [(11,"31333"),(13,"31333"),(13,"33313"),(14,"31333")],
   [(9,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
   [(8,"13333"),(9,"13333"),(11,"13333"),(8,"13333")],
   [(10,"13333"),(11,"33313"),(8,"13333"),(9,"13333")],
   [(11,"13333"),(11,"33313"),(8,"13333"),(9,"13333")],
   [(11,"31333"),(11,"1133113"),(10,"31333"),(12,"13333")]][10*low.toNat+5*d.toNat+s.val]!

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

theorem spill_first (c d : Bool) : spill (initial c d)=d := by decide +revert +kernel

theorem spill_step (d : Bool) (m : Mode) :
    spill (advance d m)=(spill m && !(d ^^ active m)) := by
  cases m <;> decide +revert +kernel

end Rule30.Two.Renewal.Pipeline
