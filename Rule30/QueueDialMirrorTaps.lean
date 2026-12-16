import Rule30.QueueDialMirrorTrial

/-! Two packed orbit certificates give the exact pair of neighboring probe depths in the trial. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

namespace Trial
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxHeartbeats 1000000
variable (m : Bool)

private theorem one :
    Ray.walk (packed m >>> 6) (1*2^8)=(packed m >>> 6) ^^^ 1 := by
  cases m <;> exact Fast.Film.verify (w:=25) (n:=9) (by decide +kernel)

private theorem two :
    Ray.walk (packed m) (1*2^11)=packed m ^^^ 1 := by
  cases m <;> exact Fast.Film.verify (w:=31) (n:=12) (by decide +kernel)

theorem positions : tap (input m) 1= -21 ∧ tap (input m) 2= -27 := by
  have a : Fast.Top (clock (input m)).x (-27) (packed m) := packedTop m
  have b : Fast.Top (clock (input m)).x (-21) (packed m >>> 6) := a.higher 6
  unfold tap
  rw [show rank (input m) 1+1=8 by rfl,show rank (input m) 2+1=11 by rfl]
  exact ⟨(clock (input m)).locate (j:=8) b (one m),(clock (input m)).locate (j:=11) a (two m)⟩

end Trial

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
