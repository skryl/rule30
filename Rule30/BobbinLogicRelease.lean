import Rule30.BobbinLogicReel

/-! Two ways to stop the same regenerative pair. Each arm leaves exactly
one additional pulse. The operands are arbitrary naturals. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

/-- False keeps the counts separate. True adds them. -/
def stop : Bool → Tape
  | false => [4,4,3,0,0,0,1,3,2,1,1,1,4,1,3,0,0,0,1,3,0,1,4,0,4,2,1,0,3,0,0,2,0,0,0,4,0,0,3,0,0,0,1,3]
  | true => [4,4,3,0,0,0,1,3,2,1,1,1,4,1,3,0,0,0,1,3,0,0,2,0,3,1,4,3,1,4,3,1,0,0,4,3,0,2,4,1,3,0,1,0,4,1,4,0]

def hand : Bool → Tape
  | false => [4,0,0,1,3,1,0,4,2,0,0,1,4,0,2,1,0,4,0,4,2,1,1,1,4,2,1,1,4,0,0,1,0,0,0,4,0,0,1,0,1,0,4,0]
  | true => [4,0,0,1,3,1,0,4,2,0,0,1,4,0,2,1,0,4,0,4,2,0,3,1,3,2,1,0,0,0,0,1,0,4,3,2,0,3,2,4,1,3,0,1,0,1,1,1]

def leave : Bool → Tape
  | false => [4,4,0,0,1,2,1,3,4,0,0,0,0,2,3,2,2,0,1,4,3,1,4,1,4,2,3,1,2,0,4,3,1,2,1,0,0,0,1,0,3,3,1,0]
  | true => [4,4,0,0,1,2,1,3,4,0,0,0,0,2,3,2,2,0,1,4,3,0,4,2,2,0,1,1,4,3,4,4,0,0,3,4,1,1,4,0,2,3,0,3,1,1,2,1]

def first (sum : Bool) : Digit := if sum then 2 else 0

theorem west_stop (sum : Bool) :
    Sends (stop sum) west (hand sum) [first sum] := by
  apply sound
  cases sum <;> decide +kernel

theorem east_stop (sum : Bool) :
    Sends (hand sum) east (leave sum) [2] := by
  apply sound
  cases sum <;> decide +kernel

theorem finish (sum : Bool) (m n : Nat) : Sends (stop sum) (pair m n) (leave sum)
    (ticks (first sum) (m+1) ++ ticks 2 (n+1)) := by
  have a : Sends (stop sum) [1] (stop sum) [first sum] := by
    apply sound; cases sum <;> decide +kernel
  have b : Sends (hand sum) [2] (hand sum) [2] := by
    apply sound; cases sum <;> decide +kernel
  have h := (((copies a m).join (west_stop sum)).join (copies b n)).join (east_stop sum)
  rw [ticks_add,ticks_add 2]
  simpa only [pair,List.append_assoc,show ticks (first sum) 1 = [first sum] by rfl,
    show ticks 2 1 = [2] by rfl] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
