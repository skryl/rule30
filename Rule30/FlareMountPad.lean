import Rule30.FlareForestGrowth
import Rule30.CompassQueueBinaryPath
import Rule30.CompassQueueFlareClock
import Rule30.RayPeriod

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

/-- p is the program actually parsed. q supplies the alarm mask.
For the complete aligned certificate p and q are identical. -/
def half (p : Program) := ((raw p).length+1)/2
def power (p : Program) := (half p).log2+1+half p
def period (p : Program) := 2^power p

def space (p q : Program) (n : Nat) :=
  ((period p*(2^allot q n*5)+571)/572)*q.size
def pad (p q : Program) (w : Word) := w++List.replicate (space p q w.length) false
def limit (p q : Program) (n : Nat) := allot q (n+space p q n)
def startAt (p q : Program) (n : Nat) := endAt q (n+space p q n)+1

variable {p q : Program} {a b : Nat} {w : Word}

theorem extended (p q : Program) (w : Word) :
    (pad p q w).length=w.length+space p q w.length := by simp [pad]

theorem stretch (p q : Program) (n : Nat) :
    period p*(2^allot q n*5)≤572*limit p q n := by
  have z := enough q (n+space p q n)
  have y : (period p*(2^allot q n*5)+571)/572≤space p q n :=
    Nat.le_mul_of_pos_right _ q.positive
  unfold limit;omega

theorem sameMask (h : a%q.size=b%q.size) (m : Nat) :
    layer q a m=layer q b m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [layer,layer,ih]
    funext i
    exact samePhase h _ _

theorem blanks (q : Program) (f : Mask q) (a n : Nat) :
    sees q a f (List.replicate n false)=false := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,sees,ih]

theorem invariant (p q : Program) (w : Word) :
    persistent q (pad p q w)=persistent q w := by
  have e : (pad p q w).length%q.size=w.length%q.size := by
    rw [extended,space,Nat.add_mul_mod_self_right]
  rw [persistent,persistent,lasting,lasting,sameMask e,pad,splitWord,blanks,Bool.or_false]

theorem current (p q : Program) (w : Word) :
    startAt p q w.length=endAt q (pad p q w).length+1 := by rw [startAt,extended]

theorem before (p q : Program) (n : Nat) : 21<startAt p q n := by
  unfold startAt endAt last Mill.point Mill.base;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
