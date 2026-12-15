import Rule30.CompassQueueFlareKeyBound

/-! A key aligned with a moving Queue tap tests the head of a
genuine launch. The polarity is fixed by the clock and address.
The geometric bound limits all such tests on one installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Fast (Clock)
open Pulse (Word)
open CTS (Config)
open Plan (Target)

theorem digits (j : Nat) (w : Word) :
    launch j w%2^(j+2)=2^j+(if w.head?=some true then 2^(j+1) else 0) := by
  rw [formula,Nat.pow_add,Nat.mul_mod_mul_left,Nat.pow_succ]
  cases w with
  | nil => simp [body]
  | cons b w =>
    cases b <;> simp [body,Bool.toNat]
    · rw [show (4+8*body w+1)%4=1 by omega,Nat.mul_one]
    rw [show (6+8*body w+1)%4=3 by omega]
    omega

def reference (c : Clock) (j : Nat) := c.offset (2^j) (j+2)
def polarity (c : Clock) (j : Nat) :=
  !(c.row (reference c j) (c.tap (j+1)))

variable {c : Clock} {n j : Nat} {w : Word}

theorem head (e : c.E+n=launch j w) :
    c.row n (c.tap (j+1))=polarity c j ↔ w.head?=some true := by
  let d := if w.head?=some true then 2^(j+1) else 0
  have a : c.E+(reference c j+d)=2^j+d+2^(j+2)*(c.E+1) := by
    rw [reference,←Nat.add_assoc,c.offset_age];omega
  have small : 2^j+d<2^(j+2) := by
    have z := Nat.two_pow_pos j
    unfold d
    rw [Nat.pow_succ,Nat.pow_succ]
    split <;> omega
  have g : c.matchesAt (c.row n) (c.row (reference c j+d)) (j+2)=true := by
    have y : reference c j+d=c.offset (2^j+d) (j+2) := by
      apply Nat.add_left_cancel (n:=c.E)
      rw [a,c.offset_age]
    rw [y,←Clock.check,c.test,e,digits,Nat.mod_eq_of_lt small]
  have f := (c.band ..).mp g _ (c.decrease (j+1)) (by unfold Clock.tap;omega)
  rw [f,polarity]
  by_cases v : w.head?=some true
  · rw [show d=2^(j+1) from if_pos v,Bool.eq_not_of_ne (c.front _ _).1]
    exact iff_of_true rfl v
  rw [show d=0 from if_neg v,Nat.add_zero]
  simp [v]

def Aligned (c : Clock) (n j : Nat) :=
  ∃ m, tap m=c.tap (j+1)+↑(c.P*n) ∧ Open (run c.x (c.P*n)) m (polarity c j)

theorem capture (z : begins c.x) (e : c.E+n=launch j w) (a : Aligned c n j) :
    Prefix.alarm.eventually c.x ↔ w.head?=some true := by
  obtain ⟨m,f,h⟩ := a
  rw [Prefix.hears,exact z h,f]
  exact head e

theorem qualified {p : Target} {s : Config p.prog} (z : begins c.x)
    (e : c.E+n=launch j s.tape) (m : s.phase=p.mark) (a : Aligned c n j) :
    Prefix.alarm.eventually c.x ↔ p.marked s := by
  rw [capture z e a,Target.marked]
  simp only [m,true_and]

theorem limit (z : begins c.x) (a : Aligned c n j) :
    23*↑(c.P*n:Nat)+36≤3*c.tap 0 := by
  obtain ⟨m,f,h⟩ := a
  have r := moving z h f
  have y := c.decreasing (show 0<j+1 by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
