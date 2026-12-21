import Rule30.GridRevisitMajorityHigherShiftStoreFan

/-!
All sixteen maps of one bit into two protected bits. A common
prefix of identity instructions synchronizes the eastern workspace.
Two more instructions select the map. The last 128 ticks are a
portion of the ordinary carrier used after release.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Digit)
open LampStop.Borrow.Script (Job ticks value code)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option Elab.async false

abbrev Function := Fin 16
def low (k : Function) (b : Bool) := k.val.testBit b.toNat
def other (k : Function) (b : Bool) := k.val.testBit (2+b.toNat)
def anchor := List.replicate 25 (Job.op 2 false)

def writes (k : Function) : List Job := match k.val with
  | 0 => [.op 13 true,.op 8 false]
  | 1 => [.op 5 true,.op 8 true]
  | 2 => [.op 2 false,.op 10 true]
  | 3 => [.op 3 true,.op 7 true]
  | 4 => [.op 0 false,.op 8 true]
  | 5 => [.op 1 false,.op 8 true]
  | 6 => [.op 4 true,.op 4 true]
  | 7 => [.op 2 true,.op 3 false]
  | 8 => [.op 2 false,.op 4 false]
  | 9 => [.op 8 true,.op 4 true]
  | 10 => [.op 1 false,.op 4 true]
  | 11 => [.op 7 false,.op 13 true]
  | 12 => [.op 0 true,.op 0 false]
  | 13 => [.op 2 false,.op 4 true]
  | 14 => [.op 2 false,.op 10 false]
  | _ => [.op 11 true,.op 13 true]

def script (k : Function) := anchor++writes k
def hold : List Digit :=
  (List.replicate 32 [(false,false),(false,false),(false,false),(true,true)]).flatten
def result (k : Function) (b : Bool) :=
  feed (tick (feed (initial b) (code (script k))) (true,true)) hold
def phase (g u : Bool) : Nat := 4*(!g).toNat+8*(g ^^ u).toNat
def mask : Nat := (1 <<< 90)-1
def slice (g u : Bool) := (Chart.packed (phase g u) >>> 28) &&& mask

theorem size : ∀k : Function,ticks (script k)=189 := by decide +kernel
theorem held : hold.length=128 := by decide +kernel
theorem valueAt : ∀(k : Function) (b : Bool),value b (script k)=low k b := by decide +kernel
theorem sync : ∀b : Bool,90≤(feed (initial b) (code anchor)).width := by decide +kernel
theorem fit : ∀(k : Function) (b : Bool),90≤(result k b).width ∧
    ((result k b).bits &&& mask)=slice (low k b) (other k b) := by decide +kernel

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
