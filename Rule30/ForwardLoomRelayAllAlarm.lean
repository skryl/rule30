import Rule30.ForwardLoomRelayAllPlan

/-! The full binary input determines a Relay launcher and the
remaining controller. Its first alarm tick on positives depends
only on the full input length. -/
namespace Rule30.ForwardLoom.RelayAll
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State Tape build)

def level (w : Word) := (w.length-1)/3-1
def ops (w : Word) := build (plan w)
def launcher (w : Word) := Relay.tape (level w) (firstBit w)
def marked (w : Word) := Halts CTS.next Relay.target.marked (Relay.start w)

def code : Encoding where
  left := Relay.code.left
  right := Relay.code.right
  start w := (Feed.code (ops w)).start (launcher w)
  data w := (Feed.code (ops w)).data (launcher w)

theorem placed (w : Word) :
    code.row w=Feed.row (ops w) (level w) (firstBit w) := rfl

theorem source (w : Word) :
    (ops w).foldl Switch.act (Feed.state (firstBit w))=.first ↔ marked w := by
  rw [ops,Switch.effect]
  exact classify w

theorem exact (w : Word) : Prefix.alarm.eventually (code.row w) ↔ marked w := by
  rw [placed,Feed.ordinary,source]

def clock (n : Nat) :=
  let d := Feed.delay ((n-1)/3-1)
  d+21736*(n+1)+58916*Feed.stretch d+16

theorem report (w : Word) :
    (marked w → Rotor.Front.Pair.Compass.Queue.Flare.first (code.row w) (clock w.length)) ∧
    (¬marked w → ¬rings (code.row w)) := by
  have v : clock w.length=Feed.deadline (ops w).length (Feed.delay (level w)) (Feed.delay (level w))+16 := by
    rw [ops,Switch.length,size]
    dsimp [clock,level,Feed.deadline,Feed.distance,Switch.coast]
    omega
  rw [v,placed,←source]
  exact Feed.timing _ _ _

theorem band (w : Word) :
    (code.data w).length=
      Feed.pad (4*(w.length+1)) (Feed.delay (level w)) +
      143*Feed.shifts (4*(w.length+1)) (Feed.delay (level w)) +
      Relay.size (Relay.depth (level w)) := by
  change ((Feed.code (ops w)).data (Relay.tape (level w) (firstBit w))).length=_
  rw [Feed.width,Feed.time,Relay.length,Nat.add_sub_cancel,ops,Switch.length,size]
  rfl

end Rule30.ForwardLoom.RelayAll
