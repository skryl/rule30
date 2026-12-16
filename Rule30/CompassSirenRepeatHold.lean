import Rule30.CompassSirenRepeatRead

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch Panel)
open Retry (scale)

/-- The number of full repetitions safely available before the next
packet depends on the remaining length. Even an empty tail suffices for
more than 1.3 billion opportunities. -/
def slots (u : Word) := 1302649344*2^(3*u.length)

theorem gap (u : Word) (d k : Nat) (b : d<32) (l : k<slots u) :
    body (flag++u)+1+(d+32*k)<4096*(body (u++(flag++flag))+1) := by
  rw [Queue.append,Queue.append u]
  change 2484+4096*body u+1+(d+32*k)<4096*(body u+2^(3*u.length)*10176948+1)
  unfold slots at l
  have z := Nat.two_pow_pos (3*u.length)
  omega

theorem order (p : Target) (j : Nat) (u : Word) (d k : Nat)
    (b : d<32) (l : k<slots u) :
    scale p*launch j (flag++u)+scale p*delay j d k<
      scale p*launch (j+12) (u++(flag++flag)) := by
  obtain ⟨e,a⟩ := Retry.dyadic p
  rw [a,←Nat.mul_add]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [Queue.formula,Queue.formula,delay,←Nat.mul_add,Nat.pow_add,Nat.mul_assoc,
      show 2^12=4096 from rfl]
  exact Nat.mul_lt_mul_of_pos_left (gap u d k b l) (Nat.two_pow_pos _)

variable {p : Target} {w : Word} {m s j : Nat} {v : Tape}

/-- Compare the samples to the next real launch on the same orbit. -/
theorem room (h : At p w m s) (g : after (start p w) m=packet p j (none::v)) :
    ∃ t, At p w (m+4) t ∧
      ∀ d<32, ∀ k<slots (render v), date p s (3*m) d k<t := by
  have z : after (start p w) (m+4)=packet p (j+1) (v++[none,none]) := by
    rw [add,g,cycle,write]
  have live : (after (start p w) (m+4)).tape≠[] := by
    rw [z]
    change render (v++[none,none])≠[]
    rw [join]
    simp [render,letter,flag]
  obtain ⟨t,a⟩ := complete (ready p w) live
  refine ⟨t,a,?_⟩
  intro d b k l
  have y := (Retry.age h).2
  have x := (Retry.age (p:=p) (w:=w) a).2
  rw [g] at y
  rw [z,show 3*(m+4)=3*m+12 by omega] at x
  change _=scale p*launch (3*m+12) (render (v++[none,none])) at x
  rw [join] at x
  suffices scale p*launch 0 (encode w)+date p s (3*m) d k<
      scale p*launch 0 (encode w)+t from Nat.lt_of_add_lt_add_left this
  rw [date,←Nat.add_assoc,y,x]
  exact order p (3*m) (render v) d k b l

theorem capacity (n : Nat) (v : Tape) :
    2^n≤slots (render (train n++v)) := by
  have h : n≤3*(render (train n++v)).length := by
    rw [join,List.length_append,lengthTrain];omega
  have g := Nat.pow_le_pow_right (by decide : 0<2) h
  unfold slots
  omega

end Rule30.Rotor.Front.Pair.Compass.Siren.Repeat
