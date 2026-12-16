import Rule30.TagRelayApexLaunch

/-! Four sites distinguish the sixteen pulses. A fifth site selects
phase fourteen on that same row, before the lane is installed. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)
set_option Elab.async false

def value (i : Nibble) : Nat := [4,3,9,8,12,11,5,14,13,1,6,2,0,15,10,7][i.val]!
def taps (x : Row) :=
  (x (-637)).toNat+2*(x (-629)).toNat+4*(x (-535)).toNat+8*(x (-518)).toNat

theorem injective (i j : Nibble) : value i=value j ↔ i=j := by decide +revert +kernel

private theorem readout (i : Nibble) :
    (pulse i).testBit 4=decide (i.val=14) ∧
    ((pulse i).testBit 8).toNat+2*((pulse i).testBit 16).toNat+
      4*((pulse i).testBit 110).toNat+8*((pulse i).testBit 127).toNat=value i := by
  decide +revert +kernel

theorem display {i : Nibble} {x y : Row} (h : Ready x (load y) i) :
    run x 662 (-641)=decide (i.val=14) ∧ taps (run x 662)=value i := by
  have s := (launch h).2
  have q := readout i
  rw [←s 4 (by decide),←s 8 (by decide),←s 16 (by decide),←s 110 (by decide),
    ←s 127 (by decide)] at q
  exact q

end Rule30.TagRelay.Apex
