import Rule30.ForwardLoomB75DiagonalWatch
import Rule30.TrackChimeCourierDrift

namespace Rule30.ForwardLoom.B75.Harbor
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
open Rule30.TrackChime hiding span
open Rule30.TrackChime.Trio (State)
open Rule30.HiddenTile.Ivy.Bud (Stored)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! The lower controller is selected by the initial active state.
All three controllers use exactly the same flight duration and
launch coordinates. Only the five-cell message changes with the bit. -/

abbrev Lane := Fin 3
def state (a : Lane) : State := ⟨a.val,by omega⟩
def lag (a : Lane) := delay (Diagonal.encode (state a))
def flight (a : Lane) := 57+9*lag a
def spanIn (a : Lane) := 99-2*lag a
def spanOut (a : Lane) := 798+2*lag a
def listen (a : Lane) := 598-9*lag a
def site (a : Lane) : Int := 200+11*↑(lag a)
def raw (b : Bool) := if b then (94:Nat) else 90
def label (a : Lane) (b : Bool) := Diagonal.result (Diagonal.encode (state a)) b

def patch (a : Lane) : Nat := [0xd8d1ccfc346ce5e262efacf,
  0x445e393025785115be82f72a,0x1a7d4c64c8cd6c952f2a81dc][a.val]!
def head (a : Lane) (b : Bool) :=
  join 1 (spanIn a) (patch a) (code (Courier.label b))

def edges (a : Lane) : Nat := [0x3333998eeccccccce603999b30e63,
  0x1998d8d8ce663b336c36e666cd80d8d8cc0e66,
  0xcd8d98e5b0ee636000ccccccd833633036c36e666c][a.val]!
def link (a : Lane) := Direct.install (flight a) (spanIn a) (patch a) (edges a)
def face (a : Lane) := Diagonal.plate.jam (lag a)
def clock (a : Lane) := Diagonal.plate.clock (9*lag a)
def lens (a : Lane) := Direct.install (listen a) (spanOut a) (face a) (clock a)
def entry (a : Lane) (b : Bool) := join 1 (spanOut a) (face a) (raw b)

theorem casesLane (a : Lane) : a=0 ∨ a=1 ∨ a=2 := by decide +revert +kernel

theorem timing (a : Lane) :
    flight a+listen a=655 ∧ 242+(↑(flight a)-↑(spanIn a):Int)=site a ∧
    (↑(listen a)-↑(spanOut a):Int)= -(site a) := by decide +revert +kernel

theorem arrival (b : Bool) :
    (raw b).testBit 0=false ∧ (raw b).testBit 1=true ∧ (raw b).testBit 2=b ∧
    (raw b).testBit 3=true ∧ (raw b).testBit 4=true ∧ (raw b).testBit 5=false ∧
    (raw b).testBit 6=true := by decide +revert +kernel

end Rule30.ForwardLoom.B75.Harbor
