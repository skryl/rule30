import Rule30.TrackChimeGate
import Rule30.TagRelayApexBeaconLongTable

/-! A four-subslot update of the five high-pulse recognition states.
Subslots are ordered so that each live state samples exactly once,
and a newly written state ignores every remaining subslot. -/
namespace Rule30.TrackChime.Beat
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open TagRelay.Sixteen.Switch (Table)
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev State := Fin 5
abbrev Kind := Fin 4
abbrev Pin := Fin 4

/-- Classes of input phases. -/
def kind (t : Nat) : Kind :=
  if t%35=26 then 1 else if t%35=6 then 2 else if t%35=23 then 3 else 0

def high (h : Kind) (s : State) : State :=
  if s=4 then 4 else
  if h=1 then (if s=2 then 3 else 1) else
  if h=2 then 1 else
  if h=3 then (if s=1 then 2 else if s=3 then 4 else 0) else 0

def latch (h : Kind) (s : State) (b : Bool) := if b then high h s else s

def pin (h : Kind) (k : Nat) : Pin :=
  if h=1 ∨ h=2 then [1,3,2,0][k%4]! else [0,2,1,3][k%4]!

def touch (h : Kind) (r : Pin) (s : State) (b : Bool) : State :=
  if s.val=r.val then latch h s b else s

def four (h : Kind) (s : State) (a b c d : Bool) :=
  touch h (pin h 3)
    (touch h (pin h 2)
      (touch h (pin h 1)
        (touch h (pin h 0) s a) b) c) d

def choose (h : Kind) (s : State) (a b c d : Bool) :=
  if s.val=(pin h 0).val then a else if s.val=(pin h 1).val then b
  else if s.val=(pin h 2).val then c else if s.val=(pin h 3).val then d else false

theorem cycle (h : Kind) (s : State) (a b c d : Bool) :
    four h s a b c d=latch h s (choose h s a b c d) := by decide +revert +kernel

theorem samples (h : Kind) (s : State) (b : Bool) :
    latch h s (choose h s b b b b)=latch h s b := by decide +revert +kernel

theorem closed (h : Kind) (r : Pin) (b : Bool) : touch h r 4 b=4 :=
  if_neg (by omega)

def encode (r : Pin) (s : State) : Nibble :=
  if s=4 then 6 else [5,9,4,12][(s.val+4-r.val)%4]!

theorem valid (r : Pin) (s : State) : Gate.accepts (encode r s) := by
  unfold Gate.accepts
  decide +revert +kernel

theorem flag (r : Pin) (s : State) (b : Bool) :
    Gate.result (encode r s) b=5 ↔ s=4 := by decide +revert +kernel

def recover (h : Kind) (r : Pin) (i : Nibble) : State :=
  if i=5 then 4 else
  if i=4 then high h ⟨r.val,by omega⟩ else
  let j := if i=11 then 1 else if i=13 then 2 else if i=12 then 3 else 0
  ⟨(r.val+j)%4,by omega⟩

theorem decode (h : Kind) (r : Pin) (s : State) (b : Bool) :
    recover h r (Gate.result (encode r s) b)=touch h r s b := by decide +revert +kernel

def waits := [1241,1241,1242,1242]
def pad := waits.map command
def inverse (i : Nibble) : Nibble :=
  [6,7,3,2,5,15,0,1,12,13,8,11,10,9,14,4][i.val]!

theorem back (i : Nibble) : Sequence.eval pad (inverse i)=i := by
  rw [pad,Sequence.eval_map]
  decide +revert +kernel

theorem cost : Sequence.size pad=493844 := rfl

def table (h : Kind) (r q : Pin) : Table :=
  fun i => inverse (encode q (recover h r i))

theorem update (h : Kind) (r q : Pin) (s : State) (b : Bool) :
    Sequence.eval pad (table h r q (Gate.result (encode r s) b))=
    encode q (touch h r s b) := by rw [table,back,decode]

end Rule30.TrackChime.Beat
