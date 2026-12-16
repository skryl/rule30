import Rule30.DoubleRelayBobbinTrackQuietReader

/-! The retry parameter is an arbitrary number of missed opportunities
per command. The reader updates its nominal counters from the actual
late sample, without looking up a missed bit or a halt date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

def late (k t r : Nat) := t+2^(k+2)*r
def ray (x : Row) (k t : Nat) := run x t (clock.tap (k+1)+(t : Int))

theorem periodic (w : Word) (k t r : Nat) :
    ray (board w) k (late k t r)=ray (board w) k t := by
  have eq (n : Nat) : ray (board w) k n=clock.row (age 0 w+n) (clock.tap (k+1)) := by
    rw [clock.add,show clock.P=1 by rfl,Nat.one_mul]
    rfl
  rw [eq,eq,late,←Nat.add_assoc]
  exact clock.periodic _ _ _ _ (clock.decreasing (by omega))

def delay (loss : Nat → Nat) : Nat → Nat
  | 0 => loss 0
  | k+1 => delay loss k+loss (k+1)

def recover (p : CTS.Program) (m : Nat) (x : Row) (loss : Nat → Nat) : Nat → Hands
  | 0 => ⟨0,m⟩
  | k+1 =>
    let s := recover p m x loss k
    advance p k s (ray x k (late k (date k s) (delay loss k)))

def tick (p : CTS.Program) (m : Nat) (x : Row) (loss : Nat → Nat) (k : Nat) :=
  late k (date k (recover p m x loss k)) (delay loss k)

def signal (p : CTS.Program) (m : Nat) (x : Row) (loss : Nat → Nat) (k : Nat) :=
  ray x k (tick p m x loss k)

theorem restored (p : CTS.Program) (m : Nat) (w : Word) (loss : Nat → Nat) (k : Nat) :
    recover p m (board w) loss k=hands p m (board w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [recover,hands]
    rw [ih,periodic]
    rfl

theorem agrees (p : CTS.Program) (w : Word) (loss : Nat → Nat) :
    signal p w.length (board w) loss=bit p w.length (board w) := by
  funext k
  rw [signal,tick,restored,periodic]
  rfl

theorem retry_bits (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :
    signal p w.length (board w) loss k=(line p w k).headD false := by
  rw [agrees,exact_bits]

theorem delayed (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :
    tick p w.length (board w) loss k+2^(k+1+2)*loss (k+1) <
      tick p w.length (board w) loss (k+1) := by
  rw [tick,tick,restored,restored,late,late,delay,Nat.mul_add]
  have a := later p w.length (board w) k
  have b : 2^(k+2)*delay loss k≤2^(k+1+2)*delay loss k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  omega

theorem ordered (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :
    tick p w.length (board w) loss k < tick p w.length (board w) loss (k+1) :=
  Nat.lt_of_le_of_lt (Nat.le_add_right ..) (delayed p w loss k)

end Rule30.DoubleRelay.Bobbin.Track.Quiet
