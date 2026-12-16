import Rule30.DoubleRelayBobbinTrackSevenWheelFlex
import Rule30.ForwardLoomB75HarborRelay

/-! Align a one-shot Harbor handoff with the seven-turn receiver, with no padding beyond a finite rank. A radial wait shifts launch by one tick and one cell, hence shifts arrival by 64,361 ticks. -/
namespace Rule30.TrackChime.Seven.Wheel.Ferry
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

def warm (d : Nat) := (2558626+3884248*d)%7340032
def pads (d : Nat) := (391*(d+2)+240022)%917504

def extra (d e n : Nat) := e+64360*(d+e)+187560*n+655

theorem unpadded (d : Nat) : extra d (warm d) 0%7340032=2110721 := by
  have h := Nat.div_add_mod (2558626+3884248*d) 7340032
  unfold extra warm
  omega

theorem padded (d : Nat) : extra d 2 (pads d)%7340032=2110721 := by
  have h := Nat.div_add_mod (391*(d+2)+240022) 917504
  unfold extra pads
  omega

def waitTicks (i d : Nat) := if 2*warm d≤3*i+3 then warm d else 2
def spins (i d : Nat) := if 2*warm d≤3*i+3 then 0 else pads d

theorem available (d : Nat) {i : Nat} (a : 0<i) : 2*waitTicks i d≤3*i+3 := by
  unfold waitTicks
  split <;> omega

theorem late (d : Nat) {i : Nat} (a : 4893353≤i) : spins i d=0 := by
  have := Nat.mod_lt (2558626+3884248*d) (by decide : 0<7340032)
  exact if_pos (by unfold warm;omega)

theorem aligned (i d : Nat) : extra d (waitTicks i d) (spins i d)%7340032=2110721 := by
  unfold waitTicks spins
  split
  · exact unpadded _
  exact padded _

theorem appointment {t z : Nat} (p : t%1048576=1) (e : z%7340032=2110721) :
    ∃m,t+z=1048576*m+13570 ∧ 1048576*m%7=t%7 := by
  exact ⟨(t+z-13570)/1048576,by omega,by omega⟩

end Rule30.TrackChime.Seven.Wheel.Ferry
