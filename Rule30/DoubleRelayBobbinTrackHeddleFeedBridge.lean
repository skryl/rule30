import Rule30.DoubleRelayBobbinTrackHeddleFeedPulse
import Rule30.DoubleRelayBobbinTrackQuietDock
import Rule30.PentaBridgeReplay
import Rule30.FlarePinPassage

/-! A single physical controller for both Penta.Bridge runs. The coordinates here are those of the original tag construction, then translated to put the moving head on the selected port. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Bridge
open Penta
open Rotor.Front.Pair.Compass.Queue.Flare (Pin.past)
open Quick.Seven.Library.Steer.Back (repair restore)
open Penta.Bridge (rawBits raw q packed)
open Quiet.Beam (veto)

variable (s : Plug)
def offset := (1640:Int)+↑s.1
def control : Row := fun j => install (fun i => s.2.testBit (i-2).toNat) (j+offset s)
def fixed : Row := Quiet.Dock.west 7163
  (Pin.past (Penta.Bridge.source false) 7163 (-1638)) (-1639) (control s)
def load (z : Nat) : Row := fun j =>
  if j< -8801 then fixed s j else if j< -27 then Penta.Bridge.strip.testBit (j+8801).toNat
  else z.testBit (j+27).toNat
def panel (b : Bool) := load s (rawBits b)
def board (b : Bool) := view (panel s b) (-offset s)

variable (b : Bool)
def aim : Row := fun j => if j< -1638 then control s j else run (Penta.Bridge.source b) 7163 j
def fitting := repair (Penta.Bridge.source b) 7163 (-1639) (aim s b)

theorem fit :
    run (fitting s b) 7163=aim s b ∧
      ∀u≤(7163:Nat),∀i>(-1639:Int)-↑(7163:Nat)+↑u,
        run (fitting s b) u i=run (Penta.Bridge.source b) u i := by
  apply restore
  intro j l
  exact if_neg (by omega)

theorem mounted : panel s b=fitting s b := by
  funext i
  rw [panel,load]
  split
  next h =>
    have e : Pin.past (Penta.Bridge.source false) 7163 (-1638)=
        Pin.past (Penta.Bridge.source b) 7163 (-1638) := by
      cases b
      · rfl
      exact Penta.Bridge.strict
    rw [fixed,e]
    apply Quiet.Dock.solve
    · intro p u
      rw [(fit s b).1,aim,if_pos (by omega)]
    · intro timeIndex
      simp only [Pin.past,Rotor.Front.Pair.Compass.Queue.Flare.Beam.past,
        show (-1639:Int)+1= -1638 by decide]
      rw [(fit s b).2 _ (by omega) _ (by omega),(fit s b).2 _ (by omega) _ (by omega)]
    omega
  next h =>
    have f := (fit s b).2 0 (by omega) i (by omega)
    rw [run,run] at f
    rw [f]
    split
    next l => exact (Penta.Bridge.shared b i l).symm
    next l =>
      have g := Penta.Bridge.inputTop b (i+27).toNat
      rw [show (-27:Int)+↑(i+27).toNat=i by omega] at g
      exact g.symm

theorem shared (j : Int) (l : j<offset s-27 ∨ offset s+1<j) : board s false j=board s true j := by
  simp only [board,view,panel,load]
  split
  · rfl
  split
  · rfl
  have h (v : Bool) : rawBits v<2^(-offset s+j+27).toNat :=
    Nat.lt_of_lt_of_le (show rawBits v<2^29 by cases v <;> decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow (h false),Nat.testBit_lt_two_pow (h true)]

theorem region (u : Nat) (j : Int) (l : -8801≤j-↑u) :
    run (panel s b) u j=run (Penta.Bridge.source b) u j := by
  rw [mounted]
  apply light_cone
  intro i p _
  have v := (fit s b).2 0 (by omega) i (by omega)
  rw [run,run] at v
  exact v

theorem stream (u : Nat) (j : Int) (l : -27≤j-↑u) :
    run (panel s b) u j=run (raw b) u j :=
  (region s b u j (by omega)).trans (Penta.Bridge.keep b u j l)

theorem start : Ready (run (board s b) 7163) := by
  apply (armed (fun j => s.2.testBit (j-2).toNat)).replace
  intro i l
  rw [board,view_run,view,mounted,(fit s b).1,aim,if_pos (by unfold offset;omega),control,
    show -offset s+i+offset s=i by omega]

theorem preloaded : Packet.Has (run (board s b) 7163) 2 s.1 s.2 := by
  intro k l
  rw [board,view_run,view,mounted,(fit s b).1,aim,if_pos (by unfold offset;omega),control,
    show -offset s+(2+↑k)+offset s=2+↑k by omega,install,
    if_neg (by omega),if_neg (by omega),show (2+↑k-2:Int).toNat=k by omega]

theorem west : Base (board s b) (-3-32*↑(7163:Nat)) (96-71*↑(7163:Nat)) :=
  Rotor.Front.Pair.Compass.Queue.Flare.Back.past (start s b).1

theorem east (j : Int) (h : offset s+1<j) : board s b j=false := by
  rw [board,view,panel,load,if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show rawBits b<2^29 by cases b <;> decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem generated : run (board s b) 2776 (4389+↑s.1)=b := by
  rw [board,view_run,view,show -offset s+(4389+↑s.1)=2749 by unfold offset;omega,
    stream _ _ _ _ (by decide),Penta.Bridge.same]

end Bridge

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
