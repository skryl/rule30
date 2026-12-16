import Rule30.DoubleRelayBobbinTrackTimingSignature

/-! The target low-bit residue is sharp. A fixed immortal Track
program supplies misses one bit short, both with phase six known
and with the phase omitted. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Binary (body)
open TrackSignal (Anchor atRank)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def sample : Word := [false,false,true,false,false]
def miss19 : Word := [false,false,true,false,true,false,false,false,false,false]
def miss23 : Word := [false,true,false,false,true,false,false,false,false,false]

theorem immortal19 : ¬Weave.Stops (machine sample).compile (false,miss19) := by
  rw [TrackSignal.selected (P:=sample) (s:=0) (by exact ⟨rfl,rfl⟩) miss19 1 true rfl rfl]
  decide

theorem immortal23 : ¬Weave.Stops (machine sample).compile (false,miss23) := by
  rw [TrackSignal.selected (P:=sample) (s:=0) (by exact ⟨rfl,rfl⟩) miss23 1 true rfl rfl]
  decide

theorem sharp19 :
    (atRank sample miss19 190).phase.val=6 ∧
    body (atRank sample miss19 190).tape%2^19=1024 ∧
    body (atRank sample miss19 190).tape%2^20=525312 := by
  decide +kernel

theorem sharp23 :
    (atRank sample miss23 72).phase.val=0 ∧
    body (atRank sample miss23 72).tape%2^23=1024 ∧
    body (atRank sample miss23 72).tape%2^24=8389632 := by
  decide +kernel

end Rule30.DoubleRelay.Bobbin.Track.Timing
