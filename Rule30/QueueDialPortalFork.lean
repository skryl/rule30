import Rule30.QueueDialPortalFlow

/-! The selected raw slot is produced by the first two sweeps, before the continuation takes over. -/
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

def gated (m h j : Nat) (w v : Word) :=
  load m (ForwardLoom.B67.Parity.right m h w.length) w (tile (stride h) m (ForwardLoom.B67.Parity.left m h j w.length) v)

def generated (P : Word) (m h j : Nat) (w v : Word) :=
  cargo P m (ForwardLoom.B67.Parity.right m h w.length) w (tile (stride h) m (ForwardLoom.B67.Parity.left m h j w.length) v)

variable {P : Word} {m j h : Nat} {w : Word}

theorem dimension (p : pulse P m j) (g : fits m h w.length) (z : w.length%2=0) (v : Word) :
    (generated P m h j w v).length=stride h*v.length+stride h/4 := by
  rw [generated,total P m _ p.len _ _ z,ForwardLoom.B67.Parity.tile_width p.len (ForwardLoom.B67.Parity.space m j h _ g)]
  have y : stride h/4=2^h := (Track.quarters h).2.1
  unfold ForwardLoom.B67.Parity.Fits at g
  unfold ForwardLoom.B67.Parity.right
  omega

theorem action (p : pulse P m j) (g : fits m h w.length) (v : Word)
    (i : Nat) (hi : i<v.length) :
    (generated P m h j w v)[stride h*i+stride h/2]?=(ForwardLoom.B67.Parity.choose (vote w) v)[i]? := by
  have d := ForwardLoom.B67.Parity.location p g
  have u := ForwardLoom.B67.Parity.space m j h _ g
  have l := ForwardLoom.B67.Parity.displacement p u (vote w)
  have b := Nat.mul_le_mul_left (stride h) hi
  rw [Nat.mul_succ] at b
  rw [generated,cargo,List.getElem?_append_right (by omega),
    show stride h*i+stride h/2-(leaves P m false w).length =
      stride h*i+(ForwardLoom.B67.Parity.left m h j w.length+j+ForwardLoom.B67.Parity.cost m (vote w)) by omega,
    List.getElem?_append_left (by rw [ForwardLoom.B67.Parity.tile_width p.len u];omega),ForwardLoom.B67.Parity.sample p u _ _ _ hi]

theorem fork (p : pulse P m j) (g : fits m h w.length) (z : w.length%2=0) (v : Word) :
    (machine P).state (false,gated m h j w v) (2+(h+2))=
      (false,(ForwardLoom.B67.Parity.choose (vote w) v).flatMap (Track.emit P)) := by
  rw [Weave.Machine.advance,gated,flow P m _ p.len _ _ z]
  exact Track.progression P (generated P m h j w v) (stride h) h v.length rfl
    (dimension p g z v) _ (ForwardLoom.B67.Parity.choose_length _ _) (action p g v)

theorem outcome (p : pulse P m j) (g : fits m h w.length) (z : w.length%2=0) (v : Word) :
    Weave.Stops (machine P).compile (false,gated m h j w v) ↔
      vote w=true ∨ Weave.Stops (machine P).compile (false,v.flatMap (Track.emit P)) := by
  rw [Track.shifted _ _ (2+(h+2)),fork p g z]
  cases vote w
  · simp [ForwardLoom.B67.Parity.choose]
  rw [ForwardLoom.B67.Parity.choose,if_pos rfl,Track.Z,Track.emit_zeros]
  exact iff_of_true (Track.zeros _ _ _) (Or.inl rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
