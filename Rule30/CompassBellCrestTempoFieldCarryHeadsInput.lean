import Rule30.CompassBellCrestTempoFieldCarryHeadsPair

/-! The physical field receives one fresh operand per data block.
Extra zero operands reserve source-step time for two complete passes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity parityAppend deck leading remaining)
def warm (w : Word) := z (w.length/10)
def prep (w : Word) := warm w++w
def feed (w u : Word) := leading (prep w) (warm w++u)
def seed (w : Word) := Phase.seed (prep w)
def spot (w u : Word) := Phase.spot (prep w) (warm w++u)
def deadline (w : Word) := Phase.deadline (prep w)
def count (w : Word) := (deck (prep w)).length

theorem clean (w u : Word) : parity (warm w++u)=parity u := by
  rw [parityAppend,warm,z,Phase.zeros,Bool.false_xor]

theorem answer (w : Word) : parity (prep w)=parity w := clean w w

theorem physical (w : Word) : Ready (seed w) (count w) (deck (prep w)) false :=
  Phase.physical (prep w)

theorem alarm (w : Word) (i : Nat) :
    Column.Heartbeat.breaks (seed w) i ↔
      Halts CTS.next target.marked (start w) ∧ i=deadline w := by
  rw [marked,seed,Phase.alarm,Phase.marked,answer]
  rfl

theorem overall (w : Word) :
    count w=(w.length/10+w.length)/128+(w.length/10+w.length)+1 := by
  rw [count,Phase.count]
  simp only [prep,warm,z,List.length_append,List.length_replicate]

theorem enough (w : Word) : begin w<time (feed w [])+1097 := by
  simp only [begin,first,second,time,feed,leading,Phase.cards,Phase.padding,warm,z,
    List.length_append,List.length_map,List.length_replicate,List.length_nil]
  omega

theorem timeFor (w u : Word) : time (feed w u)=time (feed w [])+1668*u.length := by
  simp only [time,feed,leading,Phase.cards,List.length_append,List.length_map,List.length_nil]
  omega

theorem dataTouch (u v : Word) (b : Bool) :
    let w := u++b::v
    Phase.Touch (seed w) (count w) (time (feed w u)+1100+delay (parity u)) (spot w u)
      (remaining v) false (parity u) b := by
  let w := u++b::v
  have h := Phase.dataTouch (warm w++u) v b
  dsimp only at h
  rw [Phase.hits,clean,List.append_assoc] at h
  exact h

theorem lastTouch (w : Word) :
    Phase.Touch (seed w) (count w) (time (feed w w)+1100+delay (parity w)) (spot w w)
      [] true (parity w) true := by
  have h := Phase.lastTouch (prep w)
  rw [Phase.sentinel,answer] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
