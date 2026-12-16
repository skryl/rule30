import Rule30.CouplerClimbAlarm
import Rule30.Locality

/-! Preserve the eastern part of any running row, or supply a fixed
initial prefix for a single exposed input followed by arbitrary data. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Climb
open QueueVeto.Contact

def fit (x : Row) (d : Int) (n : Nat) (c : Bool) :=
  Latch.fit x (16*n) (edge d n+123) (lay (edge d n) 0 (word c))

variable (x : Row) (d : Int) (n : Nat) (c : Bool)

theorem armed : Arm (fit x d n c) d n c := by
  unfold Arm fit
  rw [(Latch.fitted ..).1]
  constructor
  · intro i
    exact (if_pos (by omega : edge d n-↑i≤edge d n+123)).trans
      (lower (edge d n) 0 (word c) i)
  intro i hi
  exact ((if_pos (by omega : edge d n+1+↑i≤edge d n+123)).trans
    (upper (edge d n) 0 (word c) i)).symm

theorem preserved (u : Nat) (a : u≤16*n) (i : Int)
    (l : d+107*↑n+123+↑u<i) : run (fit x d n c) u i=run x u i := by
  have h := (Latch.fitted x (16*n) (edge d n+123) (lay (edge d n) 0 (word c))).2
  exact h u a i (by unfold edge;omega)

theorem live :
    ((∃ u, three (fit x d n c) d u) ↔ sample x d n=c) ∧
    ((∃ u, two (fit x d n c) d u) ↔ sample x d n=c) := by
  have a := (armed x d n c).detector
  have e : sample (fit x d n c) d n=sample x d n :=
    preserved x d n c _ (by omega) _ (by unfold edge;omega)
  rwa [e] at a

def pin (d : Int) (n : Nat) := d+139*↑n+124
def blank (d : Int) (n : Nat) (c : Bool) := fit (fun _ => false) d n c

def Fixed (x : Row) (d : Int) (n : Nat) (c : Bool) :=
  ∀ j<pin d n, x j=blank d n c j

variable {x d n c} {j : Int} {u : Nat}

private theorem clear (h : u≤16*n) (l : d+107*↑n+123+↑u<j) :
    run (blank d n c) u j=false := by
  have z (t : Nat) (i : Int) : run (fun _ => false) t i=false := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih => rw [run,step,ih,ih,ih];rfl
  exact (preserved _ _ _ _ _ h j l).trans (z _ _)

theorem Fixed.same (h : Fixed x d n c) (l : j+↑u<pin d n) :
    run x u j=run (blank d n c) u j :=
  light_cone fun i _ hi => h i (by omega)

theorem Fixed.arm (h : Fixed x d n c) : Arm x d n c := by
  have a : Arm (blank d n c) d n c := armed _ _ _ _
  constructor
  · intro i
    rw [h.same (by unfold edge pin;omega)]
    exact a.1 i
  intro i hi
  rw [h.same (by unfold edge pin;omega)]
  exact a.2 i hi

theorem Fixed.travel (h : Fixed x d n c) (a : u≤16*n) :
    run x u (pin d n-↑u)=x (pin d n) := by
  induction u with
  | zero => simp [run]
  | succ u ih =>
    rw [run,step,show pin d n-↑(u+1:Nat)+1=pin d n-↑u by omega,ih (by omega),
      h.same (by omega),h.same (by omega),
      clear (by omega) (by unfold pin;omega),clear (by omega) (by unfold pin;omega)]
    cases x (pin d n) <;> rfl

theorem Fixed.read (h : Fixed x d n c) : sample x d n=x (pin d n) := by
  rw [sample,show edge d n+124=pin d n-↑(16*n:Nat) by unfold edge pin;omega]
  exact h.travel (by omega)

theorem Fixed.detector (h : Fixed x d n c) :
    ((∃ t, three x d t) ↔ x (pin d n)=c) ∧
    ((∃ t, two x d t) ↔ x (pin d n)=c) := by
  rw [←h.read]
  exact h.arm.detector

end Climb
end Rule30.Coupler
