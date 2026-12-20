import Rule30.TrackSpoolQuotientDelayFlow

/-!
An unbounded count from a single pulse. The selected cells depend
only on the initial west tape. Their values are triangular binary
digits, so an external reader can recover the low n bits from n
sites. The same tape and same arrival serve all precisions.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Time
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

def toggle (v : Arithmetic.Tape) : Transform := fun u i => u i ^^ v i

theorem lawful (v : Arithmetic.Tape) : Unitriangular (toggle v) := by
  intro x y i _
  unfold toggle
  generalize x i=a
  generalize y i=b
  generalize v i=c
  cases a <;> cases b <;> cases c <;> rfl

theorem twice (x y : Arithmetic.Tape) : toggle x (toggle x y)=y := by
  funext i
  simp [toggle,Bool.xor_assoc]

def lap (v : Arithmetic.Tape) : Transform := fun x =>
  toggle v (flow 3060 (toggle v x))

theorem laps (v : Arithmetic.Tape) (m : Nat) :
    iterate (lap v) m Odometer.blank=toggle v (flow (3060*m) v) := by
  induction m with
  | zero =>
    funext i
    change false=(v i ^^ v i)
    simp
  | succ m ih =>
    rw [iterate]
    change lap v (iterate (lap v) m Odometer.blank)=_
    rw [ih,lap,twice,Nat.mul_succ,roll]

variable {v : Arithmetic.Tape} {k : Nat}

def register (h : Accumulator.Front v k) : Odometer.Clock where
  step := lap v
  lawful := by
    unfold lap
    generalize (3060:Nat) = t
    exact ((lawful v).comp (law t)).comp (lawful v)
  bound := fun i => k+2*(3060*2^i)
  live := by
    intro i
    have a : 0<2^i := Nat.two_pow_pos _
    rw [laps,toggle,(forward h (3060*2^i)).1,h.2 _ (by omega)]
    rfl

def delay (v : Arithmetic.Tape) (A : Nat) : Transform := fun y => flow A (toggle v y)

attribute [local irreducible] flow

theorem value (h : Accumulator.Front v k) (A m : Nat) :
    delay v A ((register h).state m)=flow (A+3060*m) v := by
  simp only [delay,Odometer.Clock.state,register]
  rw [laps,twice,Nat.add_comm A,roll]

theorem recovers (h : Accumulator.Front v k) (A d n : Nat) :
    (register h).decode (delay v A) (flow (A+3060*d) v) n=d%2^n := by
  apply (register h).read (delay:=delay v A) ((lawful v).comp (law A))
  intro i _
  rw [Odometer.Clock.sample,show delay v A ((register h).state d)=_
    from value h A d]

theorem opposite (h : Accumulator.Front v k) (A d i : Nat) :
    flow (A+3060*(d+2^i)) v ((register h).tap i)=
      !flow (A+3060*d) v ((register h).tap i) := by
  rw [←value h,←value h]
  exact (register h).flip ((lawful v).comp (law A)) d i

end Rule30.TrackSpool.Quotient.Delay.Time
