import Rule30.TrackChimeOctet
import Rule30.TrackChimeTrioAlarm
import Rule30.TrackChimeCycleDetect

/-! Duplicate all four Trio stages. At an even block the live half
tests the selected stage. At an odd block the resting half bypasses
both samples. Each block switches halves, independently of the data. -/
namespace Rule30.TrackChime.Octet
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open TagRelay.Sixteen.Switch (Table)
open Beat (Kind Pin)
open Trio (State)
set_option Elab.async false
set_option maxHeartbeats 2400000

def encode (r : Pin) (d : Bool) (s : State) : Nibble :=
  if d then [12,10,13,2][s.val]! else if s=3 then 6 else
    [5,9,4][(s.val+3-r.val)%3]!

def touch (h : Kind) (r : Pin) (d : Bool) (s : State) (b : Bool) :=
  if d then s else Trio.touch h r s b

def recover (h : Kind) (r : Pin) (i : Nibble) : Bool × State :=
  if i=10 then (true,0) else if i=15 then (true,1) else
  if i=0 then (true,2) else if i=8 then (true,3) else
  if i=5 then (false,3) else if i=3 then (false,Trio.high h r) else
  let j := if i=11 then 1 else if i=14 then 2 else 0
  (false,⟨(r.val+j)%3,by omega⟩)

theorem valid (r : Pin) (d : Bool) (s : State) : accepts (encode r d s) := by
  unfold accepts
  decide +revert +kernel

theorem request (r : Pin) (d : Bool) (s : State) (l : r≠3) :
    encode r d s=5 ↔ d=false ∧ s=r := by decide +revert +kernel

theorem flag (r : Pin) (d : Bool) (s : State) (b : Bool) :
    result (encode r d s) b=5 ↔ d=false ∧ s=3 := by decide +revert +kernel

theorem decode (h : Kind) (r : Pin) (d : Bool) (s : State) (b : Bool) (l : r≠3) :
    recover h r (result (encode r d s) b)=(d,touch h r d s b) := by
  decide +revert +kernel

def waits := List.replicate 9 442
def pad := waits.map command
def inverse (i : Nibble) : Nibble :=
  [4,12,11,2,15,5,1,10,0,8,6,14,7,3,13,9][i.val]!

theorem back (i : Nibble) : Sequence.eval pad (inverse i)=i := by
  rw [pad,Sequence.eval_map]
  decide +revert +kernel

theorem cost : Sequence.size pad=492336 := rfl

def table (h : Kind) (r q : Pin) (change : Bool) : Table := fun i =>
  let z := recover h r i
  inverse (encode q (z.1 ^^ change) z.2)

theorem update (h : Kind) (r q : Pin) (d change : Bool) (s : State) (b : Bool) (l : r≠3) :
    Sequence.eval pad (table h r q change (result (encode r d s) b))=
      encode q (d ^^ change) (touch h r d s b) := by
  simp only [table,back,decode h r d s b l]

end Rule30.TrackChime.Octet
