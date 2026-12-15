import Rule30.DoubleTapeProbeBeamPulse

/-! Count consecutive low bits and inspect that count at the
successive deadlines. Latch the index of the first acceptance.
The ray is fixed and no history of individual samples is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

def recent (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then 0 else recent f n+1

theorem recent.run (f : Nat → Bool) (i n : Nat) :
    n<recent f (i+n+1) ↔ ∀ u≤n, f (i+u)=false := by
  induction n with
  | zero =>
    simp only [Nat.add_zero,recent]
    cases e : f i <;> simp [e]
  | succ n ih =>
    rw [recent,show i+n.succ=i+n+1 by omega]
    cases e : f (i+n+1)
    · change n.succ<recent f (i+n+1)+1 ↔ _
      rw [Nat.succ_lt_succ_iff,ih]
      refine ⟨fun h u l => ?_,fun g u l => g _ (by omega)⟩
      by_cases a : u=n+1
      · rw [a,Nat.add_comm n 1,show i+(1+n)=i+n+1 by omega,e]
      exact h _ (by omega)
    change n.succ<0 ↔ _
    refine ⟨fun l => by omega,fun g => ?_⟩
    have q := g (n+1) (by omega)
    rw [show i+(n+1)=i+n+1 by omega,e] at q
    contradiction

def candidate (r d : Nat) (f : Nat → Bool) (i : Nat) :=
  decide ((r+i)%16=0 ∧ d/2<recent f (256*i+d/2+1))

def record (r d : Nat) (f : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | i+1 =>
    match record r d f i with
    | some u => some u
    | none => if candidate r d f i then some i else none

def listen (k r d : Nat) (f : Nat → Bool) :=
  (record r d f (radix (k+1))).getD 0

theorem candidate.correct {t r : Nat} (l : r%16=t%16) (i k : Nat) :
    candidate r (address k) (signal t (address k)) i=test (advance (start t) i) (k+1) := by
  have e : (r+i)%16=(t+i)%16 := by omega
  have b : advance (start t) i=start (t+i) := (advance.add ..).symm
  apply Bool.eq_iff_iff.mpr
  rw [b,←pulse.correct,candidate,decide_eq_true_eq,recent.run,e,pulse,
    Bool.and_eq_true,decide_eq_true_eq,zeros.correct]
  simp only [signal.later]

theorem record.correct {t r : Nat} (l : r%16=t%16) (k i : Nat) :
    record r (address k) (signal t (address k)) i=
      if wait (start t) (k+1)<i then some (wait (start t) (k+1)) else none := by
  have a := start.valid t
  induction i with
  | zero => simp [record]
  | succ i ih =>
    rw [record,ih]
    by_cases e : wait (start t) (k+1)<i
    · rw [if_pos e,if_pos (show wait (start t) (k+1)<i+1 by omega)]
    rw [if_neg e,candidate.correct l]
    by_cases q : i=wait (start t) (k+1)
    · simp [q,a.arrive]
    rw [a.first _ _ (by omega),if_neg (show ¬wait (start t) (k+1)<i+1 by omega)]
    rfl

theorem listen.correct {t r : Nat} (l : r%16=t%16) (k : Nat) :
    Beam.listen k r (address k) (signal t (address k))=wait (start t) (k+1) := by
  rw [Beam.listen,record.correct l,if_pos (wait.lt ..)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
