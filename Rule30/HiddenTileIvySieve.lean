import Rule30.HiddenTileIvyPrefix

/-! The four possible arrivals are separated by one fixed
242-ray command. Every case uses the same output date and
the same complete western boundary history. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Ruler (frame)
open Rotor.Front.Pair.Compass (bit)
open Packet (Has evolve)
open Plan.Packed (join)
open Stride (parse checkSteps elapsed)

def face := 0x18b65587fb14c79d0827deefb54054d8268d29083628a13c09150d77ab2f
def calm := 0xcde14bd6951d5c18b65587fb14c79d0827deefb54054d8268d29083628a13c09150d77ab2f
def edges := 0xcd8cdb0e5b0e58d8d999b359b30e63999999b333333996c3633636366cccc336366c3b3336e58cccccc3
def clock (t : Nat) := edges >>> (2*t)
def jam (i : Slot) := join 1 242 (evolve calm (wait i)) (cover i)
def release (i : Slot) : Nat := [56808,36976,106420,177308][i.val]!
def stride (i : Slot) := parse [
  "33331313333333333333333333331331333133333333331133333331333133",
  "3333333333333333333333333331333331333333333333333333133",
  "133333313333333313333333331333333333333333333333331331",
  "3333333313333333333333333333333333333333333333311"][i.val]!

set_option maxHeartbeats 24000000
set_option maxRecDepth 5000

theorem timing (i : Slot) : wait i+elapsed (stride i)=168 ∧ wait i≤27 := by decide +revert +kernel

theorem checked (i : Slot) : checkSteps (release i) 18 (242+size i) (jam i) (stride i)=true := by
  decide +revert +kernel

theorem same : ∀t : Fin 27,∀r : Fin 2,(evolve calm t.val).testBit (242+r.val)=
    bit (93+11*↑t.val+r.val) := by decide +kernel

theorem before : ∀t : Fin 27,∀r : Fin 2,(evolve calm t.val).testBit r.val=
    (clock t.val).testBit r.val := by decide +kernel

theorem boundary : ∀i : Slot,∀u : Fin 168,u.val<elapsed (stride i) → ∀r : Fin 2,
    (evolve (jam i) u.val).testBit r.val=(clock (wait i+u.val)).testBit r.val := by
  decide +kernel

end Rule30.HiddenTile.Ivy
