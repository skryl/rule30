import Rule30.CanalSparePhase

namespace Rule30.Copper.Spare
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Dial.Collision (Wire)
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)
open GuardFork (Socket)
open Dart (Ray)
set_option maxRecDepth 4096
set_option Elab.async false
variable (q : Socket) (v : Word)

/-! Only the elapsed calendar drives the carrier. At the test
instant its guard is low and the actual pin complements the raw
head, with zero output on an empty continuation. -/
theorem two (n : Nat) :
    frame (carrier q).x ((carrier q).period*n) 0=decide (n%2=1) ∧
    frame (carrier q).x ((carrier q).period*n) 1=false := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin]
    have d : 0<pitch q := (Dart.range _ _).1
    exact ⟨gap _ _ (by omega),gap _ _ (by omega)⟩
  | succ n ih =>
    have a := Ruler.front (carrier q).flip ((carrier q).period*n)
    rw [←Ruler.add,Nat.add_comm] at a
    rw [Nat.mul_succ,Bool.eq_not_of_ne a.1,ih.1,a.2 1 (by decide),ih.2]
    by_cases h : n%2=1
    · rw [decide_eq_true h,decide_eq_false (by omega)]
      decide
    rw [decide_eq_false h,decide_eq_true (by omega)]
    decide

theorem observed {w : Word} (e : age 0 v+q.elapsed=age q.command w) :
    actual q v 0= !(w.headD true) ∧ actual q v 1=false := by
  have f : count q v=(carrier q).period*body w := by
    have t : age q.command w=5*2^q.command+2^(q.command+1)*body w := by
      rw [age,Nat.mul_add,Nat.mul_comm _ 5,Nat.pow_succ,←Nat.mul_assoc,Nat.add_comm]
    rw [count,cycles,e,t,Nat.add_sub_cancel_left,speed,Nat.mul_assoc]
  rw [actual,f,(two q _).1,(two q _).2]
  cases w with
  | nil => decide
  | cons a w => cases a <;> simp [body,Bool.toNat] <;> omega

end Rule30.Copper.Spare
