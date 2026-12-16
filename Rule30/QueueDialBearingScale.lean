import Rule30.CompassQueueFlareClock
import Rule30.CompassQueueFlareFocusOrigin
import Rule30.CompassQueueFastRun
import Rule30.PentaPulseRead

/-! One phase-38 Flare west supplies a dyadic queue clock at every depth. The eastern data are unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (line)
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false

variable (p : CTS.Program) (w : Word)

def seed : Row := fun i => if i<0 then Flare.bit (38+i) else TrackOrigin.root p w i
def field := frame (seed p w) 1
def east := Flare.Focus.rawOrigin (TrackOrigin.tag p w)
def level := Flare.Focus.orderOf (TrackOrigin.tag p w)
def base := (w.length:Int)+1

theorem power : (east p w).P=2^level p w := Flare.Focus.power _

theorem west : Flare.Base (field p w) (-31) 47 := by
  intro i h
  rw [field,frame,run,run,Rule30.step,Int.natCast_one,seed,seed,seed,
      if_pos (by omega),if_pos (by omega),if_pos (by omega),
      show 38+(i+1-1)=38+(i+1)-1 by omega,
      show 38+(i+1+1)=38+(i+1)+1 by omega,Flare.tick]
  congr 1;omega

theorem same (i : Int) (l : 0≤i) : field p w i=(east p w).x i := by
  have h : ∀j≥0,seed p w j=(Flare.Focus.train (TrackOrigin.tag p w)).seed j := by
    intro j g
    rw [seed,if_neg (by omega),TrackOrigin.raw];rfl
  exact Ruler.same h 1 _ l

def clock : Clock where
  x := field p w
  d := base w
  P := (east p w).P
  E := 0
  H i h := by
    have d : 0≤i := by unfold base at h;omega
    rw [Ruler.same (same p w) _ _ d,(east p w).H i d,same p w i d]
  B j := (base w-Flare.inspect (-31) (2^(level p w+j))).toNat
  L j := by
    have l := Flare.interior (-31) (2^(level p w+j))
    rw [power,←Nat.pow_add,show base w-↑(base w-Flare.inspect (-31)
        (2^(level p w+j))).toNat=Flare.inspect (-31) (2^(level p w+j)) by unfold base;omega]
    exact (west p w).changed _

theorem band (j : Nat) :
    Flare.inspect (-31) ((clock p w).P*2^j) ≤ (clock p w).tap j := by
  have d := (clock p w).change j
  apply Int.le_of_not_gt
  intro h
  apply (west p w).changed (level p w+j)
  rw [Nat.pow_add,←power]
  exact d.2 _ h

theorem low (j : Nat) : (clock p w).tap j<0 := by
  have d := (clock p w).change j
  apply Int.lt_of_not_ge
  intro h
  apply d.1
  change frame (field p w) ((east p w).P*2^j) _=field p w _
  rw [Ruler.same (same p w) _ _ h,same p w _ h]
  exact (east p w).fixed _ _ h

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
