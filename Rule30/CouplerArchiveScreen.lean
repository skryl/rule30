import Rule30.CouplerArchivePickup

/-! None of the eight received words is compatible with the
ordinary travelling western field. The finite check tries both
values of every unmasked eastern neighbour. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

def fits (t v u : Nat) :=
  (if t+14≤87 then (rollback 13 (v >>> t) u).testBit 0 == v.testBit (t-26)
   else true) &&
  (if t+40≤87 then v.testBit t || ((rollback 12 (v >>> t) u).testBit 26 == u.testBit 0)
   else true)

theorem feasible (e : Trace x i v) (f : Tail x i t v u) (h : t<87) (l : 26≤t)
    (g : Western x i) : fits t v u=true := by
  have a := recent e f h
  rw [fits,Bool.and_eq_true]
  constructor
  · split
    · rename_i z
      have b := retreat a 13 0 (by omega)
      have p := (g (t-26) (by omega)).1
      rw [show t-26+26=t by omega,e _ (by omega)] at p
      rw [Nat.add_zero] at b
      rw [beq_iff_eq,←b]
      exact p
    rfl
  split
  · rename_i z
    have b := retreat a 12 26 (by omega)
    have p := (g t (by omega)).2
    rw [←b,show i-↑(12:Nat)=i-12 by omega,p]
    have w := f 0 (by omega)
    rw [Nat.add_zero,e _ h] at w
    cases w₁ : v.testBit t
    · rw [w₁,Bool.false_or,Bool.false_or] at w
      rw [w]
      simp
    rfl
  rfl

def reject (v : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,u =>
    let t := 26+k
    (!fits t v (2*u) || reject v k (2*u)) &&
      (v.testBit t || !fits t v (2*u+1) || reject v k (2*u+1))

theorem accepted (e : Trace x i v) (l : k≤60) (f : Tail x i (26+k) v u)
    (g : Western x i) : reject v k u=false := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [reject]
    rw [←Nat.add_assoc] at f
    rcases extend e f (by omega) with d|⟨r,d⟩
    · rw [feasible e d (by omega) (by omega) g,ih (by omega) d]
      simp
    rw [r,feasible e d (by omega) (by omega) g,ih (by omega) d]
    simp

end Rule30.Coupler.Archive.Pickup
