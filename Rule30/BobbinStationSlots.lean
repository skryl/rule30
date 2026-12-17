import Lean.Elab.Term
import Rule30.BobbinStationSource

/-!
Two storage positions at tick 1088 can be varied independently on the
11 run. The final flag is their conjunction. Intermediate gate values
can differ from the ordinary runs with the same initial data labels.
-/
namespace Rule30.Quad.Command.BobbinStation.Slots
open Lean
open Stream (advance)

def front := script.take 4
def back := script.drop 4
def first := back.take 128
def middle := (back.drop 128).take 88
def last := back.drop 216

/-- Propose two intermediate values per case to limit kernel memory.
Each segment of each proposal is checked independently below. -/
elab "stationCheckpoint% " count:num "," idx:num : term => do
  let i := idx.getNat
  let a := Pair.register .storage (i.testBit 0) (i.testBit 1)
  return mkRawNatLit (advance a ((script.drop 4).take count.getNat))

private def left : Bool → Bool → Nat
  | false,false => stationCheckpoint% 128,0
  | true,false => stationCheckpoint% 128,1
  | false,true => stationCheckpoint% 128,2
  | true,true => stationCheckpoint% 128,3

private def right : Bool → Bool → Nat
  | false,false => stationCheckpoint% 216,0
  | true,false => stationCheckpoint% 216,1
  | false,true => stationCheckpoint% 216,2
  | true,true => stationCheckpoint% 216,3

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 50000000

private theorem step1 (p q : Bool) :
    advance (Pair.register .storage p q) first=left p q := by
  cases p <;> cases q <;> decide +kernel

private theorem step2 (p q : Bool) :
    advance (left p q) middle=right p q := by
  cases p <;> cases q <;> decide +kernel

private theorem step3 (p q : Bool) :
    (advance (right p q) last).testBit 5=(p && q) := by
  cases p <;> cases q <;> decide +kernel

theorem flag (p q : Bool) :
    (advance (Pair.register .storage p q) back).testBit 5=(p && q) := by
  have eq : back=first++middle++last := by decide +kernel
  rw [eq,Stream.join,Stream.join,step1,step2,step3]

end Rule30.Quad.Command.BobbinStation.Slots
