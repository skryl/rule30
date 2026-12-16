import Rule30.ForwardLoomBraidBell110LinkSource

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Refrain (program current aligned ready)
open Watched.Control.Motion.Vault (Ray.walk)
open Chime (key)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem taps :
    let c := sender true
    c.tap 2=(13:Int)+↑(30:Nat) ∧
    c.tap 3=(13:Int)+↑(29:Nat) ∧
    c.tap 4=(13:Int)+↑(27:Nat) ∧
    c.tap 5=(13:Int)+↑(24:Nat) ∧
    c.tap 6=(13:Int)+↑(23:Nat) ∧
    c.tap 7=(13:Int)+↑(16:Nat) ∧
    c.tap 8=(13:Int)+↑(15:Nat) ∧
    c.tap 9=(13:Int)+↑(12:Nat) :=
  ⟨locate true 2 30 (by decide +kernel),
    locate true 3 29 (by decide +kernel),
    locate true 4 27 (by decide +kernel),
    locate true 5 24 (by decide +kernel),
    locate true 6 23 (by decide +kernel),
    locate true 7 16 (by decide +kernel),
    locate true 8 15 (by decide +kernel),
    locate true 9 12 (by decide +kernel)⟩

def firstFour (i : Nat) :=
  let c := sender true
  (c.row i (c.tap 2),c.row i (c.tap 3),c.row i (c.tap 4),c.row i (c.tap 5))

def nextFour (i : Nat) :=
  let c := sender true
  (c.row i (c.tap 6),c.row i (c.tap 7),c.row i (c.tap 8),c.row i (c.tap 9))

theorem writes :
    firstFour 0=(false,false,false,true) ∧
    firstFour 85=key ∧ firstFour 91=key ∧
    nextFour 91=(true,false,false,true) ∧ nextFour 1439=key := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := taps
  simp only [firstFour,nextFour,a,b,c,d,e,f,g,h,readAt]
  decide +kernel


theorem rewrite :
    let x := seed true
    (run x 2878 2914,run x 2878 2907,run x 2878 2906,run x 2878 2903)=key := by
  obtain ⟨_,_,_,_,e,f,g,h⟩ := taps
  have u := writes.2.2.2.2
  simp only [nextFour,e,f,g,h] at u
  exact u

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
