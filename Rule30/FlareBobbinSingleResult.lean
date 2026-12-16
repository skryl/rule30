import Rule30.FlareBobbinSingleTests

/-! First spatial alarms after the two interventions and exact fixed-column alarm for either one-record input. -/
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

variable (n : Nat)

theorem generatedDelay : first (cut n 100 142) (1517+26*n) := by
  have h := Rounds.afterFlip (m:=9) (i:=1) (r:=10) (e:=142) (k:=132)
    (ready n false) (highTop n false) (by decide +kernel) (by decide) (by decide)
  rw [show 10+(11*132+11+flightTime (n+1))=1517+26*n by unfold flightTime;omega] at h
  exact h

theorem terminalDelay : first (cut n 236 278) (1293+26*n) := by
  have h := Rounds.afterFlip (m:=21) (i:=5) (r:=6) (e:=278) (k:=112)
    (ready n false) (highTop n false) (by decide +kernel) (by decide) (by decide)
  rw [show 6+(11*112+11+flightTime (n+1))=1293+26*n by unfold flightTime;omega] at h
  exact h

def edit (n t e i : Nat) :=
  if i<29+t then run (x n false) i else run (cut n t e) (i-(29+t))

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
    report (edit n 100 142) (1646+26*n) ∧
    report (edit n 236 278) (1558+26*n) := by
  exact ⟨absolute n (by decide) (generatedDelay n) (by omega),
    absolute n (by decide) (terminalDelay n) (by omega)⟩

theorem result (b : Bool) :
    let row := (code n).row (tape b)
    let q := c n b
    row=q.x ∧ row (q.tap 4)=b ∧
    (exhausts b ↔ stopped q) ∧
    (exhausts b ↔ Column.detects row) ∧
    (b=false → Column.Heartbeat.breaks row (1348+26*n)) ∧
    (b=true → Column.Heartbeat.intact row) := by
  dsimp only
  rw [install]
  refine ⟨rfl,literal n b,halt (tape b) (c:=c n b) rfl,exactAlarm n b,?_,?_⟩
  · rintro rfl;exact (positive n).2
  rintro rfl
  exact (Column.Heartbeat.exact_clock (lowRest n true).ready.armed).mpr (silent n)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
