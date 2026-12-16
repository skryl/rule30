import Rule30.FlareBobbinElevenTests

/-! The first spatial alarm under each diagnostic is strictly delayed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Resend.Rise (Chain sealedAt Neutral)
open Ruler (frame)
open Fast (Clock Top)
variable {k j : Nat}

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

variable (n : Nat)

theorem generatedDelay : first (cut n 100 166) (1407+26*n) := by
  have h := Rounds.afterFlip (m:=9) (i:=1) (r:=10) (e:=166) (k:=122)
    ((rest n 1 11).ready.armed) (highTop n 1 11) (by decide +kernel) (by decide) (by decide)
  rw [show 10+(11*122+11+flightTime (n+1))=1407+26*n by unfold flightTime;omega] at h
  exact h

theorem terminalDelay : first (cut n 236 302) (1150+26*n) := by
  have h := Rounds.afterFlip (m:=21) (i:=5) (r:=6) (e:=302) (k:=99)
    ((rest n 1 11).ready.armed) (highTop n 1 11) (by decide +kernel) (by decide) (by decide)
  rw [show 6+(11*99+11+flightTime (n+1))=1150+26*n by unfold flightTime;omega] at h
  exact h

def edit (n t e i : Nat) :=
  if i<29+t then run (board n 1 11) i else run (cut n t e) (i-(29+t))

def report (f : Nat → Row) (j : Nat) :=
  lit (f j) ∧ ∀ i<j,¬lit (f i)

theorem absolute {e s : Nat} (l : 29+t<1349) (p : first (cut n t e) k)
    (v : s=29+t+k) : report (edit n t e) s := by
  constructor
  · rw [edit,if_neg (by omega),show s-(29+t)=k by omega]
    exact p.1
  intro i hi
  rw [edit]
  split
  · exact (spatial n).2 _ (by omega)
  exact p.2 _ (by omega)

theorem delays :
    report (edit n 100 166) (1536+26*n) ∧
    report (edit n 236 302) (1415+26*n) := by
  exact ⟨absolute n (by decide) (generatedDelay n) (by omega),
    absolute n (by decide) (terminalDelay n) (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven
