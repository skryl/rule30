import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualLand

/-!
Short standalone timing source. One q2 follows an arbitrary number
of physical 20-site pads. The pads are all the same. No sample or
register data are encoded in them.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4100

def tap (j : Int) (n : Nat) := j+20*↑n
def train (j : Int) (n : Nat) : Row := fun i=>
  if i<tap j n then Dial.initial (tap j n) (Dial.pads n++[.op 0]) i
  else if i<tap j n+16 then (trit.state 2).testBit (i-tap j n).toNat else false

theorem empty (j : Int) (n : Nat) {i : Int} (l : tap j n+16≤i) : train j n i=false := by
  rw [train,if_neg (by omega),if_neg (by omega)]

theorem emitted (j : Int) (n : Nat) :
    Start (train j n) (tap j n) 2 (Dial.pads n++[.op 0]) := by
  refine ⟨(Dial.stockReady _ _).copy (fun _ l=>if_pos l),?_⟩
  intro i l
  rw [train,if_neg (by omega),if_pos (by omega),
      show (tap j n+↑i-tap j n).toNat=i by omega]

theorem delay (j : Int) (n : Nat) : Pending (train j n) j (12*n) true := by
  have s := emitted j n
  have u := whole (Dial.pads n) s
  have d := Start.skip (Dial.pads n) s
  have b := Guard.head (n:=0) (cut (Dial.pads n) s.tape)
  obtain ⟨f,g,w⟩ := Dial.padsScore n 2
  have e : tap j n-↑(20*n:Nat)=j := by unfold tap;omega
  rw [f,g,e] at u
  rw [g,e] at b
  rw [f,g,w,e] at d
  exact Zero.pending (b:=true) ⟨u,b,d.reg⟩

theorem input (j : Int) (n : Nat) (v : Bool) :
    Pending (train j (8*n+v.toNat)) j (0+wait n v) true := by
  rw [show 0+wait n v=12*(8*n+v.toNat) by unfold wait;omega]
  exact delay _ _

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
