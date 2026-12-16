import Rule30.TrackChimeSlot

/-! Three consecutive high phases 26, 23, 26 suffice for the triplet
test. The machine needs only two sampling subslots per block. At each
phase the remaining nonterminal state would ignore the input anyway. -/
namespace Rule30.TrackChime.Trio
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open TagRelay.Sixteen.Switch (Table)
open Beat (Kind Pin kind pad)
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev State := Fin 4

def high (h : Kind) (s : State) : State :=
  if s=3 then 3 else if h=1 then (if s=2 then 3 else 1)
  else if h=3 ∧ s=1 then 2 else 0

def latch (h : Kind) (s : State) (b : Bool) := if b then high h s else s

def pin (h : Kind) (k : Nat) : Pin :=
  if k%2=0 then 2 else if h=1 then 0 else 1

def touch (h : Kind) (r : Pin) (s : State) (b : Bool) : State :=
  if s.val=r.val then latch h s b else s

def choose (s : State) (a b : Bool) := if s=2 then a else b

theorem cycle (h : Kind) (s : State) (a b : Bool) :
    touch h (pin h 1) (touch h (pin h 0) s a) b=latch h s (choose s a b) := by
  decide +revert +kernel

theorem closed (h : Kind) (r : Pin) (b : Bool) : touch h r 3 b=3 := by
  decide +revert +kernel

def lift (s : State) : Beat.State := if s=3 then 4 else ⟨s.val,by omega⟩
def encode (r : Pin) (s : State) := Beat.encode r (lift s)

theorem valid (r : Pin) (s : State) : Gate.accepts (encode r s) :=
  Beat.valid _ _

theorem flag (r : Pin) (s : State) (b : Bool) :
    Gate.result (encode r s) b=5 ↔ s=3 := by decide +revert +kernel

def recover (h : Kind) (r : Pin) (i : Nibble) : State :=
  if i=5 then 3 else if i=4 then high h r else
  let j := if i=11 then 1 else if i=13 then 2 else if i=12 then 3 else 0
  ⟨(r.val+j)%4,by omega⟩

theorem decode (h : Kind) (r : Pin) (s : State) (b : Bool) :
    recover h r (Gate.result (encode r s) b)=touch h r s b := by decide +revert +kernel

def table (h : Kind) (r q : Pin) : Table :=
  fun i => Beat.inverse (encode q (recover h r i))

theorem update (h : Kind) (r q : Pin) (s : State) (b : Bool) :
    Sequence.eval pad (table h r q (Gate.result (encode r s) b))=
    encode q (touch h r s b) := by rw [table,Beat.back,decode]

end Rule30.TrackChime.Trio
