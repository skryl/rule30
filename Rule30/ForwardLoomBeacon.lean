import Rule30.HiddenTileBirchContact
import Rule30.HiddenTileFirCore
import Rule30.CompassBellApertureSevenSoundPortBit
import Rule30.WatchHeadCanalEarlier
import Rule30.QuickLibrarySteerBack

/-! One clock serves both inputs. The physical comparison band
and raw table of each launch come from the live moving strip. -/
namespace Rule30.ForwardLoom.Beacon
open HiddenTile
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk)
open Mast (row inspect)

def header := 0xd9e592d44ca
theorem top : Fast.Top (row header) 0 header := by
  intro i
  rw [row,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

def reader : Clock where
  x := row header
  d := 40
  P := 2
  E := 5
  H := top.returns (k:=40) (by decide)
  B j := (40-inspect (2*2^j)).toNat
  L j := by
    have e : inspect (2*2^j)≤0 := by unfold inspect;omega
    rw [show 40-↑(40-inspect (2*2^j)).toNat=inspect (2*2^j) by omega]
    exact Mast.changed (row.western _) _

theorem tap1 : reader.tap 1=37 := by
  apply reader.locate (top.higher 37)
  rw [show reader.P=2 from rfl]
  decide

theorem tap4 : reader.tap 4=30 := by
  apply reader.locate (top.higher 30)
  rw [show reader.P=2 from rfl]
  decide +kernel

theorem tap5 : reader.tap 5=29 := by
  apply reader.locate (top.higher 29)
  rw [show reader.P=2 from rfl]
  decide +kernel

theorem tap6 : reader.tap 6=22 := by
  apply reader.locate (top.higher 22)
  rw [show reader.P=2 from rfl]
  decide +kernel

set_option maxRecDepth 5000 in
theorem tap9 : reader.tap 9=15 := by
  apply reader.locate (top.higher 15)
  rw [show reader.P=2 from rfl]
  decide +kernel

open Tower.Sentry.Canal.Compare (slab)

/-- None requests the ordinary periodic medium. Both named jobs use
the same reader, program and raw rule. -/
abbrev Job := Option Bool

def bit (j : Job) := j.getD false
def start (j : Job) := if bit j then 16 else 23
def image : Job → Nat
  | none => slab >>> 6
  | some false => header
  | some true => 0xda52ecec1ce

def Window (x : Row) (j : Job) :=
  ∀ i : Nat, start j ≤ i → i < 244 → x (0+↑i)=(image j).testBit i

theorem short (j : Job) : start j≤23 := by unfold start;split <;> decide

end Rule30.ForwardLoom.Beacon
