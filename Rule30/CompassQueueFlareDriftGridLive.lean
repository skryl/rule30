import Rule30.CompassQueueFlareDriftGridRead

/-! The silent branch reads its phase from the background itself. The same sampler works on both marked tapes and the forever productive tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)
variable {w : Word} {k : Nat}

def quietDate (j : Nat) := date j - j%2

theorem atEven (e : j%2=0) :
    run bare (quietDate j) 0=true ∧ ∀u,run bare (quietDate j) (2+shift u)=true := by
  constructor
  · rw [Mill.Socket.orbit,same (j:=38+39*1194) (by unfold quietDate date;omega)]
    decide
  intro u
  rw [Mill.Socket.orbit,same (j:=40+39*1194) (by unfold quietDate date shift;omega)]
  decide

theorem atOdd (e : j%2≠0) : run bare (quietDate j) 0=false := by
  rw [Mill.Socket.orbit,same (j:=38+39*1193) (by unfold quietDate date;omega)]
  decide

theorem quietRead (m j : Nat) :
    let y := run bare (quietDate j)
    display m y=Scan.source (pairs (m+1)) j ∧
      quietDate (j+1)=quietDate j+delay m y := by
  dsimp only
  rw [Scan.living,Scan.steady]
  by_cases a : j%2=0
  · have r := atEven a
    have f : find m (run bare (quietDate j))=none := by
      rw [find,if_pos r.1,clear (fun _ _ => r.2 _)]
    simp [display,delay,f,r.1,a]
    unfold quietDate date
    omega
  have r := atOdd a
  have f : find m (run bare (quietDate j))=none := by simp [find,r]
  simp [display,delay,f,r,a]
  unfold quietDate date
  omega

def sampleTime (m : Nat) (x : Row) : Nat → Nat
  | 0 => 1194
  | j+1 =>
    let t := sampleTime m x j
    t + delay m (run x t)

theorem timeLive (m j : Nat) : sampleTime m bare j=quietDate j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [sampleTime,ih,←(quietRead m j).2]

theorem timeMarked (l : i≤m) (e : j≤limit m i b) :
    sampleTime m (both.row (variant m i b)) j=date j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sampleTime,ih (by omega),(marked l (by omega : j≤limit m i b)).2]
    unfold date
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
