import Rule30.QueueDialRippleWait

/-! The two station replies have the same propagation overhead.
Reflect twice about the reply dates to cancel this overhead exactly.
All expressions here are measured in ordinary ticks since startup. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def flip (s t u : Nat) :=
  s≤t ∧ ∃a,Orbit.third (t-s+a)=a ∧
    (∀k<a,k<Orbit.third (t-s+k)) ∧ u=t+a+a

theorem reflected (s d u : Nat) : flip s (s+2*d) u ↔ u=s+4*d := by
  unfold flip Orbit.third
  constructor
  · rintro ⟨l,a,f,g,y⟩
    by_cases h : d<a
    · have := g _ h;omega
    omega
  rintro rfl
  exact ⟨by omega,d,by omega,fun k h => by omega,by omega⟩

theorem fits (q : Nat) : q≤2^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have := Nat.two_pow_pos q
    rw [Nat.pow_succ];omega

def count (b : Bool) := if b then 1 else 5

theorem enough (q : Nat) (b : Bool) : q≤2^q*count b := by
  exact Nat.le_trans (fits q) (Nat.le_mul_of_pos_right _ (by cases b <;> decide))

def pop (x : Row) (s : Nat) (b : Bool) (t : Nat) :=
  ∃q u m,search x s q ∧ wait (layer x q) (6*s+q) (count b) u ∧
    flip (6*s) (6*s+q+q) m ∧ flip m (u+q) (6*t)

theorem duration (s q : Nat) (b : Bool) (t : Nat) (e : accepts root s q) :
    pop root s b t ↔ t=s+2*(2^q*count b) := by
  have h := enough q b
  have a (m : Nat) : flip (6*s) (6*s+q+q) m ↔ m=6*s+4*q := by
    rw [show 6*s+q+q=6*s+2*q by omega,reflected]
  have l : flip (6*s+4*q) (6*s+q+6*(2^q*count b)+q) (6*t) ↔ t=s+2*(2^q*count b) := by
    rw [show 6*s+q+6*(2^q*count b)+q=6*s+4*q+2*(3*(2^q*count b)-q) by omega,reflected]
    omega
  rw [pop]
  constructor
  · rintro ⟨r,u,m,y,z,f,g⟩
    have := (picked _ _ e _).mp y
    subst r
    rw [apart s q e] at z
    rw [a] at f
    subst u m;exact l.mp g
  intro g
  exact ⟨q,_,_,(picked _ _ e _).mpr rfl,(apart s q e _ _).mpr rfl,(a _).mpr rfl,l.mpr g⟩

theorem popped (n : Nat) (b : Bool) (v : Word) (t : Nat) :
    pop root (release (3*n) (b::v)) b t ↔ t=release (3*(n+1)) v := by
  rw [duration _ _ _ _ (selected n b v),Nat.mul_succ 3 n,←Gauge.gap (3*n) b v]
  cases b <;> simp [station,count,Nat.pow_add] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
