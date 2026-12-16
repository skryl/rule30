import Rule30.CompassQueueFlareResendTrainScan

/-! Whole packet histories through the ordinary catch. The earlier
edit preserves only the first packet, the later edit the first four. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

def four (i : Nat) := decide (i=83 ∨ i=127 ∨ i=215 ∨ i=237)
def five (i : Nat) := four i || decide (i=316)
def one (i : Nat) := decide (i=83)

def verify (p : Nat → Bool) (t r e m y : Nat) :=
  (Rounds.cycle y%16==8) &&
  trace p (t+r) m (Rounds.depart (t%11) e y r)

private theorem tested : trace five 0 29 (fuel true)=true := by decide +kernel

private theorem earlyTest : Rounds.waits (verify one 27 6 45 26) 2 (fuel true)=true :=
  by decide +kernel

private theorem lateTest : Rounds.waits (verify four 63 3 80 23) 5 (fuel true)=true :=
  by decide +kernel

variable (n : Nat)

theorem ordinary (l : t<319) :
    packet (run (board n true) t) (site n) ↔ five t=true := by
  simpa only [Nat.zero_add] using complete (ready n true) (top n true) tested t l

def diagnostic (t e i : Nat) :=
  if i<t then run (board n true) i else run (cut n t e) (i-t)

theorem edited {p : Nat → Bool} {r e m : Nat}
    (c : Rounds.waits (verify p t r e m) (t/11) (fuel true)=true)
    (q : t%11+r=11) (b : r+14≤e)
    (a : t+r+11*m=319) (f : ∀ j<t+r,p j=five j) (l : i<319) :
    packet (diagnostic n t e i) (site n) ↔ p i=true := by
  by_cases u : i<t+r
  · rw [f i u,←ordinary n l,packet,packet]
    have v : word (diagnostic n t e i) (site n+8) 6=
        word (run (board n true) i) (site n+8) 6 := by
      apply Center.words_equal
      intro j hj
      rw [diagnostic]
      split
      · rfl
      have w := Rounds.stable (x:=board n true) (n:=n) (i:=t) (e:=e)
        (i-t) (site n+8+↑j) (by omega)
      rw [show t+(i-t)=i by omega] at w
      exact w
    rw [v]
  obtain ⟨z,v,w,y,_⟩ := Rounds.through (ready n true) (top n true) c
  rw [verify,Bool.and_eq_true,beq_iff_eq] at v
  have g := Rounds.rearmFlip (i:=t%11) (r:=r) (e:=e) w y v.1 q (by omega)
  have d := Rounds.track (i:=t%11) (e:=e) w y r (by omega) (by omega)
  have o := complete g d v.2 (i-(t+r)) (by omega)
  rw [←run_add,←run_add,show 11*(t/11)+t%11=t by omega,
    show r+(i-(t+r))=i-t by omega,show t+r+(i-(t+r))=i by omega] at o
  rw [diagnostic,if_neg (by omega)]
  exact o

theorem earlierEdit (l : i<319) :
    packet (diagnostic n 27 45 i) (site n) ↔ i=83 := by
  have z := edited n (t:=27) earlyTest (by decide) (by decide) (by decide)
    (by intro j hj;simp [one,five,four,show j≠83 by omega,show j≠127 by omega,
      show j≠215 by omega,show j≠237 by omega,show j≠316 by omega]) l
  rwa [one,decide_eq_true_eq] at z

theorem laterEdit (l : i<319) :
    packet (diagnostic n 63 80 i) (site n) ↔ four i=true := by
  exact edited n (t:=63) lateTest (by decide) (by decide) (by decide)
    (by intro j hj;simp [five,show j≠316 by omega]) l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
