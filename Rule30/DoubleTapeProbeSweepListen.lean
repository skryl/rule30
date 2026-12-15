import Rule30.DoubleTapeProbeSweepHead

/-! A full read consists of one chronological sweep at each of W
successive candidate phases. The only observations are one-bit
samples along the head path. The first successful sweep records
one temporary unary time in the range 0 through W−1. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def fold (read : Nat → Bool) (k : Nat) : Nat → Option Bool
  | 0 => none
  | i+1 =>
    match fold read k i with
    | some b => some b
    | none =>
      let t := slotTime (k+1) i
      code (read t) (read (t+radix k))

def pulse (read : Nat → Bool) (w : Nat) :=
  let ok := read 0 && read (radix w) && read (radix w*3)
  match w with
  | 0 => ok
  | k+1 => ok && (fold read k (far w)).getD false

def span (w : Nat) := block w+1
def sample (z : Memory) (w i : Nat) := pulse (bit (advance z (span w*i)) w) w

def latch (z : Memory) (w : Nat) : Nat → Option Nat
  | 0 => none
  | i+1 =>
    match latch z w i with
    | some u => some u
    | none => if sample z w i then some i else none

def listen (z : Memory) (w : Nat) := (latch z w (radix w)).getD 0

variable {z : Memory} {k w i : Nat}

theorem fold.read (z : Memory) (l : i≤far (k+1)) :
    fold (bit z (k+1)) k i=scan (advance z (radix (k+1)*3)) (k+1) k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fold,scan,ih (by omega),(slot.read z l).1]
    cases scan (advance z (radix (k+1)*3)) (k+1) k i <;> rfl

theorem pulse.read (a : Origin z) (w : Nat) : pulse (bit z w) w=test z w := by
  rw [←point.correct a]
  cases w with
  | zero => exact (mouth.read ..).symm
  | succ k =>
    simp only [point,pulse,←mouth.read,fold.read z (Nat.le_refl (far (k+1)))]
    rfl

theorem sample.correct (a : Origin z) (w i : Nat) :
    sample z w i=test (advance z i) w := by
  rw [sample,pulse.read (a.after _),span,Nat.add_mul,Nat.one_mul,Nat.add_comm,
    block,Nat.mul_assoc,advance.add,unchanged (a.valid.after _)]

theorem latch.correct (a : Origin z) (w i : Nat) :
    latch z w i=if wait z w<i then some (wait z w) else none := by
  induction i with
  | zero => simp [latch]
  | succ i ih =>
    rw [latch,ih]
    by_cases e : wait z w<i
    · rw [if_pos e,if_pos (show wait z w<i+1 by omega)]
    rw [if_neg e,sample.correct a]
    by_cases l : i=wait z w
    · simp [l,a.valid.arrive]
    rw [a.valid.first _ _ (by omega),if_neg (show ¬wait z w<i+1 by omega)]
    rfl

theorem listen.correct (a : Origin z) (w : Nat) : listen z w=wait z w := by
  rw [listen,latch.correct a,if_pos (wait.lt ..)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
