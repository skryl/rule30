import Rule30.FlareBobbinSingleVeto

/-! Check every packet start at the receiver under each of two single-cell interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s y : Memory} {k i j t n : Nat}

open ForwardLoom.Bobbin.Fifo (load)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Ruler (frame)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def diagnostic (n t e i : Nat) :=
  if i<t then run (u n false) i else run (cut n t e) (i-t)

def altered (i : Nat) := decide (i=325 ∨ i=446 ∨ i=776 ∨ i=963 ∨ i=1073 ∨ i=1128)
def four (i : Nat) := decide (i=325 ∨ i=446 ∨ i=1051 ∨ i=1106)

private theorem generatedCheck :
    Rounds.waits (Resend.Train.verify altered 100 10 142 105) 9 (high false)=true := by decide +kernel

private theorem finalCheck :
    Rounds.waits (Resend.Train.verify four 236 6 278 93) 21 (high false)=true := by decide +kernel

variable (n : Nat)

theorem scanEdit {p : Nat → Bool} {r e m : Nat}
    (c : Rounds.waits (Resend.Train.verify p t r e m) (t/11) (high false)=true)
    (q : t%11+r=11) (b : r+14≤e)
    (a : t+r+11*m=1265) (f : ∀ j<t+r,p j=false) (d : t+r≤325) (l : i<1265) :
    packet (diagnostic n t e i) (site (n+1)) ↔ p i=true := by
  by_cases s : i<t+r
  · have v : Center.Reverse.word (diagnostic n t e i) (site (n+1)+8) 6=
        Center.Reverse.word (run (u n false) i) (site (n+1)+8) 6 := by
      apply Center.words_equal
      intro j hj
      rw [diagnostic]
      split
      · rfl
      have w := Rounds.stable (x:=u n false) (n:=n+1) (i:=t) (e:=e)
        (i-t) (site (n+1)+8+↑j) (by omega)
      rw [show t+(i-t)=i by omega] at w
      exact w
    have nv : ¬packet (run (u n false) i) (site (n+1)) := by rw [packets n l];omega
    rw [f i s]
    exact iff_of_false (fun p => nv (v.symm.trans p)) (by decide)
  obtain ⟨z,v,w,y,_⟩ := Rounds.through (ready n false) (highTop n false) c
  rw [Resend.Train.verify,Bool.and_eq_true,beq_iff_eq] at v
  have g := Rounds.rearmFlip (i:=t%11) (r:=r) (e:=e) w y v.1 q (by omega)
  have z := Rounds.track (i:=t%11) (e:=e) w y r (by omega) (by omega)
  have o := Resend.Train.complete g z v.2 (i-(t+r)) (by omega)
  rw [←run_add,←run_add,show 11*(t/11)+t%11=t by omega,
    show r+(i-(t+r))=i-t by omega,show t+r+(i-(t+r))=i by omega] at o
  rw [diagnostic,if_neg (by omega)]
  exact o

theorem generated (l : i<1265) :
    packet (diagnostic n 100 142 i) (site (n+1)) ↔
      i=325 ∨ i=446 ∨ i=776 ∨ i=963 ∨ i=1073 ∨ i=1128 := by
  have z := scanEdit n (t:=100) generatedCheck (by decide) (by decide) (by decide)
    (by intro j hj;rw [altered,decide_eq_false_iff_not];omega) (by decide) l
  rwa [altered,decide_eq_true_eq] at z

theorem terminal (l : i<1265) :
    packet (diagnostic n 236 278 i) (site (n+1)) ↔
      i=325 ∨ i=446 ∨ i=1051 ∨ i=1106 := by
  have z := scanEdit n (t:=236) finalCheck (by decide) (by decide) (by decide)
    (by intro j hj;rw [four,decide_eq_false_iff_not];omega) (by decide) l
  rwa [four,decide_eq_true_eq] at z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
