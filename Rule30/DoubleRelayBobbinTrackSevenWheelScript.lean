import Rule30.DoubleRelayBobbinTrackSevenWheelTurns
import Rule30.DoubleRelayBobbinTrackSevenWheelDuo
import Rule30.DoubleRelayBobbinTrackLatchEdgeScript

/-! Specialize the two-turn and direct receivers to one fixed eight-rule
program, for arbitrary two-counter code and initial configuration.
Each implication about a machine assumes exact delivery while enabled. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open DoubleRelay.Bobbin.Track.Latch

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
variable {lit : Bool} {x : Row} {g : Nat → Nat}

def highs (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (lit : Bool) :=
  Duo.pulses Edge.Script.P (Edge.Script.word q s) lit 0

theorem dualScript (a : Armed (pair 0 4) x)
    (e : Supplies x (sent (highs q s lit) (pitch lit))) (dense : Bool) :
    ((∃j,test count dense x j) ↔ Halts (Two.step q) (Two.stopped q) s) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔
      Halts (Two.step q) (Two.stopped q) s) :=
  shared Edge.Script.tuned (Edge.Script.correct q s) (Edge.Script.last q s) a e dense

theorem directScript (a : Armed (receiver lit) x)
    (l : ∀i j,highs q s lit i → highs q s lit j → i<j → g i≤g j)
    (e : Supplies x (sent (highs q s lit) (courier lit g))) (dense : Bool) :
    ((∃j,test count dense x j) ↔ Halts (Two.step q) (Two.stopped q) s) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔
      Halts (Two.step q) (Two.stopped q) s) :=
  direct Edge.Script.tuned (Edge.Script.correct q s) (Edge.Script.last q s) l a e dense

end Rule30.TrackChime.Seven.Wheel
