import Rule30.CompassQueueFlareResendDrainTests

/-! The four one-cell changes delay the spatial alarm. Include
the initial unedited ticks in each comparison. -/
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

variable (n : Nat)

theorem writerDelay : first (cut n 3 25) (323+26*n) := by
  have h := Rounds.afterFlip (m:=0) (i:=3) (r:=8) (e:=25) (k:=26)
    (ready n false) (top n false) (by decide +kernel) (by decide) (by decide)
  rw [show 8+(11*26+11+flightTime n)=323+26*n by unfold flightTime;omega] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem transportDelay : first (cut n 21 40) (2329+26*n) := by
  have h := Rounds.afterFlip (m:=1) (i:=10) (r:=1) (e:=40) (k:=209)
    (ready n false) (top n false) (by decide +kernel) (by decide) (by decide)
  rw [show 1+(11*209+11+flightTime n)=2329+26*n by unfold flightTime;omega] at h
  exact h

theorem lastDelay : first (cut n 33 52) (568+26*n) := by
  have h := Rounds.afterFlip (m:=3) (i:=0) (r:=11) (e:=52) (k:=48)
    (ready n false) (top n false) (by decide +kernel) (by decide) (by decide)
  rw [show 11+(11*48+11+flightTime n)=568+26*n by unfold flightTime;omega] at h
  exact h

theorem emptyDelay : first (cut n 57 74) (544+26*n) := by
  have h := Rounds.afterFlip (m:=5) (i:=2) (r:=9) (e:=74) (k:=46)
    (ready n false) (top n false) (by decide +kernel) (by decide) (by decide)
  rw [show 9+(11*46+11+flightTime n)=544+26*n by unfold flightTime;omega] at h
  exact h

def report (f : Nat → Row) (j : Nat) :=
  lit (f j) ∧ ∀ i<j,¬lit (f i)

theorem absolute {e s : Nat} (l : t<304) (p : first (cut n t e) k)
    (v : s=t+k) : report (diagnostic n t e) s := by
  constructor
  · rw [diagnostic,if_neg (by omega),show s-t=k by omega]
    exact p.1
  intro i hi
  rw [diagnostic]
  split
  · exact (flight n).2.2.1.2 _ (by omega)
  exact p.2 _ (by omega)

theorem all :
    report (diagnostic n 3 25) (326+26*n) ∧
    report (diagnostic n 21 40) (2350+26*n) ∧
    report (diagnostic n 33 52) (601+26*n) ∧
    report (diagnostic n 57 74) (601+26*n) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact absolute n (by decide) (writerDelay n) (by omega)
  · exact absolute n (by decide) (transportDelay n) (by omega)
  · exact absolute n (by decide) (lastDelay n) (by omega)
  · exact absolute n (by decide) (emptyDelay n) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
