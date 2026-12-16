import Rule30.DoubleRelayBobbinTrackSevenWheelRuns
import Rule30.DoubleRelayBobbinTrackSevenWheelScript

/-! Replace arbitrary positive runs by shorter or longer ones. In
particular, deleting an entire high is allowed when another high
with the same receiver role represents it. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)

variable {P v : Word} {p q : Nat → Prop} {r s : Nat} {F : Nat → Nat → Prop}
variable {x : Row} {H : Prop} {lit : Bool}

theorem runAlarm (a : Armed (pair r s) x) (ne : r≠s)
    (g : Runs r s p q F) (grid : Gridded q) (e : Supplies x q) (dense : Bool) :
    ((∃j,test count dense x j) ↔ pairHits r s p) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ pairHits r s p) := by
  obtain ⟨u,b,z⟩ := receive grid e
  rw [detected a b,repeats a b,pairRecognized,z,g.exact ne]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem replay (t : Duo.Tuned P) (h : Emitter P v H) (safe : ¬H → Edge.Last P v)
    (a : Armed (receiver lit) x)
    (g : Runs (Duo.left lit) (Duo.right lit) (Duo.pulses P v lit 0) q F)
    (grid : Gridded q) (e : Supplies x q) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  have ne : Duo.left lit≠Duo.right lit := by cases lit <;> decide
  have z := runAlarm a ne g grid e dense
  rwa [criterion t h safe lit] at z

theorem compressed {n : Nat} (m : Fin n → Two.Instr (Fin n)) (c : Two.Config (Fin n))
    (a : Armed (receiver lit) x)
    (g : Runs (Duo.left lit) (Duo.right lit) (highs m c lit) q F)
    (grid : Gridded q) (e : Supplies x q) (dense : Bool) :
    (∃j,test count dense x j) ↔ Halts (Two.step m) (Two.stopped m) c :=
  (replay Edge.Script.tuned (Edge.Script.correct m c) (Edge.Script.last m c)
    a g grid e dense).1

end Rule30.TrackChime.Seven.Wheel
