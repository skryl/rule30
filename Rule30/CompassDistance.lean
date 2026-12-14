import Rule30.CompassRaise
import Rule30.CompassRelay

/-!
First encode a Boolean as one of two distances. After n increments,
the two counts are n+1 and n+2, with a common supply independent of
the value. Subtraction of n returns the two possibilities to 1 and 2.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Trip
open Ruler
open Motion (Tape)
open Schedule (atTime)
open Wake.Write (Command)
open FiniteDriver (Machine)

def extend : Nat → Tape → Tape
  | 0, w => w
  | n+1, w => pass false (extend n w)

def extendCode : Nat → Machine
  | 0 => Machine.identity
  | n+1 => (Driver.passCode false).comp (extendCode n)

theorem extend_ok (n : Nat) (w : Tape) : (extendCode n).run w=extend n w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extendCode,Machine.combine,Driver.pass_ok,ih,extend]

def ahead (c n : Nat) := if c=0 then 0 else c+n

def toMark (n : Nat) (w : Tape) := raise (extend n (subtract n w))
def toMarkCode (n : Nat) := raiseCode.comp ((extendCode n).comp (subtractCode n))

theorem toMark_ok (n : Nat) (w : Tape) : (toMarkCode n).run w=toMark n w := by
  rw [toMarkCode,Machine.combine,Machine.combine,raise_ok,extend_ok,subtract_ok,toMark]

variable {c n : Nat} {x : Row} {w : Tape}

theorem grow (h : Ready c (extend n w) x) :
    Ready (ahead c n) w (atTime x (820*n) (940*n)) := by
  induction n generalizing x c with
  | zero =>
    rw [Nat.mul_zero,Schedule.zero,show ahead c 0=c by unfold ahead;split <;> omega]
    exact h
  | succ n ih =>
    have a := Ready.grow (v:=false) (w:=extend n w) h
    have e := ih a
    rw [show ahead c (n+1)=ahead (update false c) n by
          unfold ahead update;split <;> simp_all <;> omega,
      show 820*(n+1)=820+820*n by omega,show 940*(n+1)=940+940*n by omega,Schedule.join]
    exact e

def time (n : Nat) := 931+820*n
def distance (n : Nat) := 1252+940*n
def count (c n : Nat) := Lift.store c+n
def stop (n : Nat) := 931+1050*n
def width (n : Nat) := 1252+945*n

theorem reach (h : Ready c (toMark n w) x) :
    Ready (count c n) (subtract n w) (atTime x (time n) (distance n)) := by
  rw [time,distance,Schedule.join]
  have e := grow (n:=n) (w:=subtract n w) (Ready.raise h)
  rw [ahead,if_neg (by unfold Lift.store;split <;> decide)] at e
  exact e

theorem shrink (h : Ready c (toMark n w) x) :
    Ready (Lift.store c) w (atTime x (stop n) (width n)) := by
  have a : n<count c n := by unfold count Lift.store;split <;> omega
  have e := (reach h).subtract a
  rw [←Schedule.join,show time n+230*n=stop n by unfold time stop;omega,
    show distance n+5*n=width n by unfold distance width;omega,count,Nat.add_sub_cancel] at e
  exact e

theorem marker (h : Ready c (toMark n w) x) :
    run x (time n) (-121+82*n)=decide (c=0) ∧
    run x (time n) (-321-120*n+202*(count c n)-2)=false := by
  have a := (reach h).1
  have v := (a.positive (by unfold count Lift.store;split <;> omega)).1
  rw [Schedule.site,show ↑(time n)-(distance n:Int)+(202*↑(count c n)-2)=
      -321-120*n+202*(count c n)-2 by unfold time distance; omega] at v
  refine ⟨?_,v⟩
  by_cases e : c=0
  · have q : 200+202*(n:Int)<gap (count c n) := by simp [gap,count,Lift.store,e];omega
    have d := a.1 _ (by omega) q
    rw [Schedule.site,show ↑(time n)-(distance n:Int)+(200+202*n) =
       -121+82*n by unfold time distance;omega,stock,bit.same (j:=93) (by omega)] at d
    rw [d,decide_eq_true e]
    decide
  rw [decide_eq_false e,
    show (-121:Int)+82*n= -321-120*n+202*↑(1+n:Nat)-2 by omega]
  rwa [count,Lift.store,if_neg e] at v

end Rule30.Rotor.Front.Pair.Compass.Port.Trip
