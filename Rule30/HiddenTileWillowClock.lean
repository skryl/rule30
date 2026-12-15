import Rule30.HiddenTileElmTiming
import Rule30.TwoFiveLibrary

/-! A Queue reader at an operating five-state packet.
Its generated one occupies an interior command site. -/
namespace Rule30.HiddenTile.Willow
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock precision)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk)
open Birch (Reads)
open Mast (row inspect)

def header := 0x13410e3475
theorem top : Fast.Top (row header) 0 header := by
  intro i
  rw [row,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

def reader : Clock where
  x := row header
  d := 35
  P := 2
  E := 5
  H := top.returns (k:=35) (by decide)
  B j := (35-inspect (2*2^j)).toNat
  L j := by
    have e : inspect (2*2^j)≤0 := by unfold inspect;omega
    rw [show 35-↑(35-inspect (2*2^j)).toNat=inspect (2*2^j) by omega]
    exact Mast.changed (row.western _) _

theorem tap1 : reader.tap 1=32 := by
  apply reader.locate (top.higher 32)
  rw [show reader.P=2 from rfl]
  decide

theorem tap4 : reader.tap 4=27 := by
  apply reader.locate (top.higher 27)
  rw [show reader.P=2 from rfl]
  decide +kernel

theorem tap6 : reader.tap 6=21 := by
  apply reader.locate (top.higher 21)
  rw [show reader.P=2 from rfl]
  decide +kernel

set_option maxRecDepth 5000 in
theorem tap9 : reader.tap 9=15 := by
  apply reader.locate (top.higher 15)
  rw [show reader.P=2 from rfl]
  decide +kernel

theorem loaded : reader.Loaded Spruce.program := by
  change [frame (Mast.row header) 1 (0+↑(36:Nat))]=[true]
  rw [top.run 1 36]
  decide

end Rule30.HiddenTile.Willow
