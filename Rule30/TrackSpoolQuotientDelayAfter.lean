import Rule30.TrackSpoolQuotientDelaySnapshot

/-!
A common continuation for ten further ticks after the first pulse.
All the timing digits remain in the *same* set of offsets, through a
different triangular change of coordinates at each tick. This uses just
the twenty-cell low pulse. It does not assume an ongoing idle clock.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Time
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

def trigger (r : Nat) : Arithmetic.Signal :=
  let q := Select.advance State.low.code r
  (q.testBit 0,q.testBit 1)

def follow : Nat → Transform
  | 0 => id
  | r+1 => fun u => act (trigger r) (follow r u)

theorem inductiveLaw (r : Nat) : Unitriangular (follow r) := by
  induction r with
  | zero => exact fun _ _ _ _ => rfl
  | succ r ih => exact ih.comp (control _)

variable {x : Row} {j : Int} {A d r : Nat}

theorem next (h : State.low.On x j) (l : r<10) :
    west (frame x (r+1)) j=act (trigger r) (west (frame x r) j) := by
  have u : Strip (frame x r) j (20-2*r) (Select.advance State.low.code r) :=
    Select.steps h r
  have a := u 0 (by omega)
  have b := u 1 (by omega)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at a b
  funext i
  rw [west,HiddenTile.advance,localRule,act]
  congr 1
  match i with
  | 0 =>
    rw [drive,trigger]
    simp only [←a,←b]
    congr 2 <;> omega
  | 1 =>
    rw [drive,trigger,west]
    simp only [←a]
    congr 2 <;> omega
  | i+2 =>
    rw [drive,west,west]
    congr 2 <;> omega

theorem post (h : State.low.On x j) (l : r≤10) :
    west (frame x r) j=follow r (west x j) := by
  induction r with
  | zero => rw [Ruler.origin];rfl
  | succ r ih => rw [next h (by omega),ih (by omega),follow]

def after (A r n : Nat) (raw : Arithmetic.Tape) :=
  (dial A).decode (fun y => follow r (phase A y)) raw n

theorem later (h : Bridge.Arrival x j 24 .low (A+3060*d))
    (e : ∀i,i<j → x i=Digits.install (fun _ => false) j A i)
    (l : r≤10) (n : Nat) :
    after A r n (west (frame x (A+3060*d+r)) j)=d%2^n := by
  rw [Ruler.add,post h.2.1 l,at_pulse h e]
  exact (dial A).read (delay:=fun y => follow r (phase A y))
    (((lawful _).comp (law A)).comp (inductiveLaw r)) _ _ _ (fun _ _ => rfl)

theorem localRead (A r n : Nat) {y z : Arithmetic.Tape}
    (h : ∀i<n,y ((dial A).tap i)=z ((dial A).tap i)) :
    after A r n y=after A r n z := by
  unfold after
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Odometer.Clock.decode,Odometer.Clock.decode,
      ih (fun _ l => h _ (by omega)),h k (by omega)]

end Rule30.TrackSpool.Quotient.Delay.Time
