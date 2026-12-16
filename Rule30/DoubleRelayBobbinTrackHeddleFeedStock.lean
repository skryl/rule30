import Rule30.DoubleRelayBobbinTrackHeddleEdit
import Rule30.DoubleRelayBobbinTrackPostReaderPulse
import Rule30.CompassQueueFlareBack
import Rule30.CompassQueueFlareClock

/-! A Flare tail at any depth and phase supports an infinite moving clock while leaving the eastern header unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x : Row} {a r : Int}

def aligned (a r : Int) := min 38 a-(min 38 a-a+r-47)%143

theorem below (a r : Int) : aligned a r≤38 ∧ aligned a r≤a := by
  unfold aligned
  omega

theorem align (h : Base x a r) : Base x (aligned a r) 47 := by
  intro i l
  rw [h i (by have := below a r;omega)]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  unfold aligned
  omega

variable (p : CTS.Program) (w : Word)

def clockOf (x : Row) (a r : Int) (west : Base x a r)
    (east : ∀j≥(38:Int),x j=Reader.east p w 38 j) : Clock where
  x := x
  d := 38
  P := Reader.period p w
  E := 0
  H i l := by
    rw [Ruler.same east _ _ l,Reader.periodic p w 38 i l,east i l]
  B j := (38-inspect (aligned a r) (2^(Reader.exponent p w+j))).toNat
  L j := by
    have e := interior (aligned a r) (2^(Reader.exponent p w+j))
    have b := below a r
    rw [Reader.period,←Nat.pow_add,show (38:Int)-
      ↑(38-inspect (aligned a r) (2^(Reader.exponent p w+j))).toNat=
      inspect (aligned a r) (2^(Reader.exponent p w+j)) by omega]
    exact (align west).changed _

def original := clockOf p w
  (fun i => if i<38 then bit (47+(i-38)) else Reader.east p w 38 i)
  38 47 (fun _ l => if_pos l) (fun _ l => if_neg (by omega))

theorem literal (i : Int) (l : 38≤i) : (original p w).x i=Reader.east p w 38 i :=
  if_neg (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
