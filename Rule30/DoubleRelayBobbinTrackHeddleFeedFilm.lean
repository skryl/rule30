import Rule30.DoubleRelayBobbinTrackHeddleFeedBridge
import Rule30.DoubleRelayBobbinTrackHeddleLink

/-! Four literal 56-bit windows on the same western preparation. The intervention, when requested, occurs at the actual singleton and nowhere else. -/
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

open Watched.Control.Motion.Vault (Ray.walk)
open Rotor.Front.Pair.Compass.Queue.Fast (Top)

variable (s : Plug) (b e : Bool)
def during := if e then veto (board s b) 2776 (4389+↑s.1) else run (board s b) 2776
def receive := run (during s b e) 4387
def block := if e then Ray.walk (packed b) 2776 ^^^ 2^8774 else Ray.walk (packed b) 2776
def endBits := Ray.walk (block b e) 4387
def cap : Nat := if b then (if e then 0x736ccbcc35c6f2 else 0x18709c46ff7817)
  else (if e then 0xee1a16238070f7 else 0x5b548dd25a72d2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem values : endBits b e &&& (2^56-1)=cap b e := by
  cases b <;> cases e <;> decide +kernel

theorem unchanged : receive s b false=run (board s b) 7163 := by
  rw [receive,during,if_neg (by decide),←run_add]

theorem stable (i : Int) (h : i<port s) : receive s b e i=run (board s b) 7163 i := by
  unfold port at h
  rw [receive,show (7163:Nat)=2776+4387 by decide,run_add]
  apply light_cone
  intro j _ u
  cases e <;> simp [during,veto,show j≠(4389+↑s.1) by omega]

theorem armed : Ready (receive s b e) :=
  (start s b).replace fun i l => stable s b e i (Int.lt_of_lt_of_le l (high s))

theorem pre : Packet.Has (receive s b e) 2 s.1 s.2 := by
  intro i l
  rw [stable _ _ _ _ (by unfold port;omega)]
  exact preloaded s b i l

theorem atHead : during s b e (4389+↑s.1)=(b ^^ e) := by
  cases e <;> simp [during,veto,generated]

theorem apart (j : Int) (h : j≠(4389+↑s.1)) : during s b e j=run (board s b) 2776 j := by
  cases e <;> simp [during,veto,h]

theorem digit (i : Nat) :
    run (board s b) 2776 (-4385+↑s.1+↑i)=(Ray.walk (packed b) 2776).testBit i := by
  rw [board,view_run,view,region _ _ _ _ (by unfold offset;omega),
    show -offset s+(-4385+↑s.1+↑i)= -8801+↑(2776:Nat)+↑i by unfold offset;omega,
    Penta.Bridge.read]

set_option exponentiation.threshold 9000 in
theorem input : Top (during s b e) (-4385+↑s.1) (block b e) := by
  intro i
  cases e with
  | false => exact digit s b i
  | true =>
    rw [during,if_pos rfl,veto,digit,block,if_pos rfl,
      Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases h : i=8774
    · rw [if_pos (by omega),decide_eq_true (by omega),Bool.xor_true]
    simp [show (-4385:Int)+↑s.1+↑i≠(4389+↑s.1) by omega,h,Ne.symm h]

theorem finalDigit (i : Nat) : receive s b e (port s+↑i)=(endBits b e).testBit i := by
  have h := (input s b e).run 4387 i
  rw [Ruler.frame,show (-4385:Int)+↑s.1+↑i+↑(4387:Nat)=port s+↑i by unfold port;omega] at h
  exact h

theorem window : Packet.Has (receive s b e) (port s) 56 (cap b e) := by
  intro i l
  rw [←values,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true l,
    Bool.and_true,finalDigit]

theorem output : receive s b e (port s)=(b ^^ e) := by
  have u := window s b e 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [←u]
  cases b <;> cases e <;> decide +kernel

end Bridge

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
