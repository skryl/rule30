import Rule30.DoubleRelayBobbinTrackSwitchbackSkipPeriod
import Rule30.PentaBridgeReplay
import Rule30.FlarePinPassage

/-! Replace the verdict hardware on Penta.Bridge by the returning
reader. The firmware and open strip do not depend on the input.
Only the 29-bit original source patch can vary. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip.Pilot
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}
open Rotor.Front.Pair.Compass
open Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open DoubleRelay.Bobbin.Track (Quiet.Dock.west Quiet.Dock.solve Quiet.Beam.veto)
open Penta.Bridge (source rawBits raw q program)
variable {w : Waits}

def control (w : Waits) (i : Int) := contact true (wire w 0) (i+1638)

def westRow (w : Waits) :=
  DoubleRelay.Bobbin.Track.Quiet.Dock.west 7163 (Pin.past (source false) 7163 (-1638)) (-1639) (control w)

def load (w : Waits) (input : Nat) : Row := fun j =>
  if j< -8801 then westRow w j
  else if j< -27 then Penta.Bridge.strip.testBit (j+8801).toNat
  else input.testBit (j+27).toNat

def board (w : Waits) (b : Bool) := load w (rawBits b)
def launch (w : Waits) (b : Bool) : Row :=
  fun i=> if i< -1638 then control w i else run (source b) 7163 i

def fitting (w : Waits) (b : Bool) :=
  repair (source b) 7163 (-1639) (launch w b)

theorem fit (w : Waits) (b : Bool) :
    run (fitting w b) 7163=launch w b ∧
      ∀u≤(7163:Nat),∀i>(-1639:Int)-↑(7163:Nat)+↑u,run (fitting w b) u i=run (source b) u i := by
  apply restore
  intro i l
  exact if_neg (by omega)

theorem shared (w : Waits) (i : Int) (l : i< -27 ∨ 1<i) :
    board w false i=board w true i := by
  simp only [board,load]
  split
  · rfl
  split
  · rfl
  have h (b : Bool) : rawBits b<2^(i+27).toNat :=
    Nat.lt_of_lt_of_le (show rawBits b<2^29 by cases b <;> decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow (h false),Nat.testBit_lt_two_pow (h true)]

theorem installed (w : Waits) (b : Bool) : board w b=fitting w b := by
  funext i
  rw [board,load]
  split
  next l =>
    have e : Pin.past (source false) 7163 (-1638)=Pin.past (source b) 7163 (-1638) := by
      cases b
      · rfl
      exact Penta.Bridge.strict
    rw [westRow,e]
    apply DoubleRelay.Bobbin.Track.Quiet.Dock.solve
    · intro p u
      rw [(fit w b).1,launch,if_pos (by omega)]
    · intro s
      simp only [Pin.past,Beam.past,show (-1639:Int)+1= -1638 by decide]
      rw [(fit w b).2 _ (by omega) _ (by omega),(fit w b).2 _ (by omega) _ (by omega)]
    omega
  next l =>
    have a := (fit w b).2 0 (by omega) i (by omega)
    rw [run,run] at a
    rw [a]
    split
    next h => exact (Penta.Bridge.shared b i h).symm
    next h =>
      have g := Penta.Bridge.inputTop b (i+27).toNat
      rw [show (-27:Int)+↑(i+27).toNat=i by omega] at g
      exact g.symm

theorem region (w : Waits) (b : Bool) (u : Nat) (j : Int) (l : -8801≤j-↑u) :
    run (board w b) u j=run (source b) u j := by
  rw [installed]
  apply light_cone
  intro i p _
  have q := (fit w b).2 0 (by omega) i (by omega)
  rw [run,run] at q
  exact q

theorem stream (w : Waits) (b : Bool) (u : Nat) (j : Int) (l : -27≤j-↑u) :
    run (board w b) u j=run (raw b) u j :=
  (region w b u j (by omega)).trans (Penta.Bridge.keep b u j l)

def receiver (w : Waits) (b : Bool) := view (run (board w b) 7163) (-1862)

theorem ready (w : Waits) (b : Bool) : Open w 0 (receiver w b) true := by
  intro i l
  rw [view,receiver,view,installed,(fit w b).1,launch,show site true=224 by rfl,
    if_pos (by omega),control,show (-1862:Int)+(224+i)+1638=i by omega]

theorem pin (w : Waits) (b : Bool) : receiver w b (site true)=b := by
  rw [receiver,view,show (-1862:Int)+site true= -1638 by rfl,
    region _ _ _ _ (by decide),Penta.Bridge.result]

theorem generated (w : Waits) (b : Bool) : run (board w b) 2776 2749=b := by
  rw [stream _ _ _ _ (by decide),Penta.Bridge.same]

end Rule30.TrackChime.Switchback.Fork.Skip.Pilot
