import Rule30.HiddenFollowPhaseSlots
import Rule30.HiddenFollowRefireStored

/-!
One fixed 1193-cell section translates the third period-17 arrival
to the initial state of a period-34 program. The period-34 command
cells are all west of this section. The second table is a diagnostic
with just the generated OR assigned a trial value at tick 155.
-/
namespace Rule30.HiddenFollow.Phase.Bridge
open HiddenTile HiddenTile.Relay

def link : Nat :=
  0x178dcf15e373ce193fdf9e158e33d1623591ed11d9bc191bb83ba9833cff48a58a3b17b4e7afc90d3bf59cbb47c39051ec4e606cbfe7144f998e1fb156541da6435e6eeab7a4dd0de718144f0ee5364763f68abac6583da65c7664ec9cf61c5d2fce1c91f696e0b8fd817b85e468b804568e3f6afb7c3e42ea89b341fc06188cae5fb98ecb2f69d588e30bd43e67e08b54c47807804

def word (a b c : Bool) := 2^1193*Loop.Refire.Station.packet a b c+link
def post (a b c d : Bool) := Cascade.change (play (word a b c) 155) 1582 d
def enter (e : Bool) := if e then State.high else State.low

def check (s : State) : Nat → Nat → Nat → Bool
  | 0, p, q => decide (q%2^s.width=s.code ∧ p%34=s.phase%34)
  | t+1, p, q => decide (eff q=pair p) && check s t (p+1) (tick q)

set_option maxRecDepth 24000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 1400
set_option Elab.async false

theorem fit : link<2^1193 := by decide +kernel

theorem actual : ∀ a b c,
    let e := (a || b) && c
    check (enter e) (1409+12*e.toNat) 3 (word a b c)=true := by
  decide +kernel

theorem trial : ∀ a b c d,
    let e := d && c
    check (enter e) (1254+12*e.toNat) 158 (post a b c d)=true := by
  decide +kernel

end Rule30.HiddenFollow.Phase.Bridge
