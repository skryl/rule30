import Rule30.QueueDialPortalDial

/-! The installed contact is a whole-period echo strictly inside a genuine generated command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


namespace Test
variable (a : Test)

theorem present (h : a.Valid) :
    a.epoch+a.launch=stamp a.U a.k a.tape :=
  reaches a.U (c:=a.board.clock) rfl (a.current h)

theorem scheduled (h : a.Valid) :
    a.board.u=a.launch+2^a.k*(4*a.turns) := by
  have g : stamp a.U a.k a.tape+2^a.k*(4*a.turns)=2^a.k*a.scale := by
    rw [stamp,age,dwell,←Nat.mul_add,←Nat.mul_add]
    apply congrArg (fun t => 2^a.k*t)
    have := a.count h;unfold scale;omega
  change 2^a.k*a.scale-a.epoch=_
  rw [←g,←a.present h,Nat.add_assoc,Nat.add_sub_cancel_left]

theorem readingAt (h : a.Valid) : a.board.lag=a.launch+a.lag := by
  rw [QueueVeto.FuseTrack.Trial.lag,a.scheduled h,lag,Nat.mul_add,Nat.mul_one,Nat.add_assoc];rfl

theorem span (h : a.Valid) :
    a.launch<a.board.lag ∧ a.board.lag<timing a.U (program a.P) (input a.W) (a.k+1) := by
  obtain ⟨s,y,_,z⟩ := move a.U (p:=program a.P) (w:=input a.W) a.board.loaded rfl (a.moving h)
  rw [a.readingAt h,←z]
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) (by omega)),
    Nat.add_lt_add_left (Nat.lt_of_lt_of_le (a.interior h) y) _⟩

theorem launched (h : a.Valid) :
    Route a.U a.board.clock (shape (program a.P)) a.k a.launch :=
  (route a.U (p:=program a.P) (w:=input a.W) a.board.loaded rfl ..).mpr ⟨a.current h,rfl⟩

theorem parseAt (h : a.Valid) (k : Nat) (v : Word) :
    probe a.U a.board.clock (raw (program a.P)).length
      (a.board.clock.row a.launch) k v=true ↔ a.k=k ∧ v=a.tape :=
  reading a.U (c:=a.board.clock) rfl (a.current h) k v

def voltage := run a.board.seed a.board.ticks a.board.site
def ray := a.board.clock.tap (a.k+1)
def pulseAt (q : Nat) :=
  frame (a.board.clock.row a.launch) (a.board.clock.P*(2^a.k+2^(a.k+2)*q)) a.ray

theorem sameTap (h : a.Valid) (q : Nat) : a.pulseAt q=a.voltage := by
  have r := a.board.clock.decrease (a.k+1)
  have p := a.board.clock.periodic (a.launch+2^a.k) (a.k+2) q a.ray r
  have f := a.board.rawTap
  rw [pulseAt,←Clock.add,←Nat.add_assoc,p]
  change _=run _ _ _
  rw [←f,←Clock.add,a.scheduled h,show a.board.j=a.k from rfl,Nat.add_right_comm]
  rw [←Nat.mul_assoc,show 2^a.k*4=2^(a.k+2) from (Nat.pow_add 2 a.k 2).symm]
  exact (a.board.clock.periodic _ _ _ _ r).symm

end Test

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
