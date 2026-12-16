import Rule30.CompassQueueFlareResendDrainPulse

/-! Recompute every six-cell packet through the original catch
after each of four separate interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Focus.Path (state)
open CTS (halted)
open Binary (age parse Move)

open Train (packet verify complete)

def diagnostic (n t e i : Nat) :=
  if i<t then run (board n false) i else run (cut n t e) (i-t)

def writerTests (i : Nat) := decide (i=193 ∨ i=259)
def none (_ : Nat) := false
def generatedTest (i : Nat) := decide (i=259)
def finalTest (i : Nat) := decide (i=226)

private theorem writerCheck :
    Rounds.waits (verify writerTests 3 8 25 24) 0 (fuel false)=true := by decide +kernel

private theorem pendingCheck :
    Rounds.waits (verify none 21 1 40 23) 1 (fuel false)=true := by decide +kernel

private theorem generatedCheck :
    Rounds.waits (verify generatedTest 33 11 52 21) 3 (fuel false)=true := by decide +kernel

private theorem finalCheck :
    Rounds.waits (verify finalTest 57 9 74 19) 5 (fuel false)=true := by decide +kernel

variable (n : Nat)

theorem scanEdit {p : Nat → Bool} {r e m : Nat}
    (c : Rounds.waits (verify p t r e m) (t/11) (fuel false)=true)
    (q : t%11+r=11) (b : r+14≤e)
    (a : t+r+11*m=275) (f : ∀ j<t+r,p j=false) (d : t+r≤226) (l : i<275) :
    packet (diagnostic n t e i) (site n) ↔ p i=true := by
  by_cases u : i<t+r
  · have v : word (diagnostic n t e i) (site n+8) 6=
        word (run (board n false) i) (site n+8) 6 := by
      apply Center.words_equal
      intro j hj
      rw [diagnostic]
      split
      · rfl
      have w := Rounds.stable (x:=board n false) (n:=n) (i:=t) (e:=e)
        (i-t) (site n+8+↑j) (by omega)
      rw [show t+(i-t)=i by omega] at w
      exact w
    have nv : ¬Train.packet (run (board n false) i) (site n) := by rw [packets n l];omega
    rw [f i u]
    exact iff_of_false (fun p => nv (v.symm.trans p)) (by decide)
  obtain ⟨z,v,w,y,_⟩ := Rounds.through (ready n false) (top n false) c
  rw [verify,Bool.and_eq_true,beq_iff_eq] at v
  have g := Rounds.rearmFlip (i:=t%11) (r:=r) (e:=e) w y v.1 q (by omega)
  have z := Rounds.track (i:=t%11) (e:=e) w y r (by omega) (by omega)
  have o := Train.complete g z v.2 (i-(t+r)) (by omega)
  rw [←run_add,←run_add,show 11*(t/11)+t%11=t by omega,
    show r+(i-(t+r))=i-t by omega,show t+r+(i-(t+r))=i by omega] at o
  rw [diagnostic,if_neg (by omega)]
  exact o

theorem written (l : i<275) :
    packet (diagnostic n 3 25 i) (site n) ↔ i=193 ∨ i=259 := by
  have z := scanEdit n (t:=3) writerCheck (by decide) (by decide) (by decide)
    (by intro j hj;rw [writerTests,decide_eq_false_iff_not];omega) (by decide) l
  rwa [writerTests,decide_eq_true_eq] at z

theorem pending (l : i<275) :
    ¬packet (diagnostic n 21 40 i) (site n) := by
  have z := scanEdit n (t:=21) pendingCheck (by decide) (by decide) (by decide)
    (fun _ _ => rfl) (by decide) l
  exact fun p => Bool.false_ne_true (z.mp p)

theorem reread (l : i<275) :
    packet (diagnostic n 33 52 i) (site n) ↔ i=259 := by
  have z := scanEdit n (t:=33) generatedCheck (by decide) (by decide) (by decide)
    (by intro j hj;rw [generatedTest,decide_eq_false_iff_not];omega) (by decide) l
  rwa [generatedTest,decide_eq_true_eq] at z

theorem terminal (l : i<275) :
    packet (diagnostic n 57 74 i) (site n) ↔ i=226 := by
  have z := scanEdit n (t:=57) finalCheck (by decide) (by decide) (by decide)
    (by intro j hj;rw [finalTest,decide_eq_false_iff_not];omega) (by decide) l
  rwa [finalTest,decide_eq_true_eq] at z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
