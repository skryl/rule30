import Rule30.QueueDialQuotaCatalog

/-! The receiver reads only stationary site two. It remains on the exact clock forever on every miss, including arbitrary nonhalting inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice slide slideRun)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks)
open Copper.GuardDuet (plate core span)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open HiddenTile.Ivy.Fifo (line takeOne tick)
local notation "program" => TrackSignal.table
set_option maxRecDepth 12000
set_option maxHeartbeats 90000


def sensor (P w tail : Word) (h n : Nat) :=
  layout (program P) tail (code P w h) n (time P w h)
def opening (P w : Word) (h n : Nat) := 143*n+durationAt P w h
def place (P w : Word) (h n : Nat) := Lead.pin (station (code P w h) n)
def due (P w : Word) (h n : Nat) := opening P w h n+Lead.due (station (code P w h) n)
def alarm (x : Row) := ∃t,double (trace x 2) t

variable (P w tail : Word) (h n : Nat)

theorem calibration :
    let q := sensor P w tail h n
    let t := opening P w h n
    run q.board t (place P w h n)=checked P w h ∧
    (window P w h →
      Hit (trace q.board 2) (due P w h n) ∧
      Flare.Cut.PulseAt (run q.board (t+28)) (place P w h n-19) false) ∧
    (¬window P w h → Quiet (trace q.board 2) ∧
      ∀s z,z<place P w h n-9 → run q.board (t+5+s) z=Flare.bit (38+z+39*↑(t+5+s:Nat))) := by
  intro q t
  have a := routed (program P) tail (code P w h) n (time P w h)
  exact ⟨a.1,fun b => a.2.1 ((check P w h).mpr b),
    fun b => a.2.2 (Bool.eq_false_iff.mpr (mt (check P w h).mp b))⟩

theorem detects : alarm (sensor P w tail h n).board ↔ window P w h := by
  have a := calibration P w tail h n
  constructor
  · rintro ⟨t,b⟩
    exact Classical.byContradiction (fun e => (a.2.2 e).1.absent t b)
  exact fun e => ⟨_,(a.2.1 e).1.first.1⟩

def pace (P w : Word) := Seal.period (program P) w
def cycles (P w : Word) (h : Nat) := pace P w*(5*2^(h+30))
def board (P w : Word) (h : Nat) := sensor P w w h (cycles P w h)
def encoding (P : Word) (h : Nat) := Seal.encode (fun w => board P w h)
def row (P w : Word) (h : Nat) := (encoding P h).row w

theorem installed : row P w h=(board P w h).board := Seal.encoded _ _

theorem inverse : row P w h=(board P w h).rewind := by
  rw [installed];symm
  apply Seal.Layout.inverse
  change pace P w∣143*cycles P w h
  rw [cycles,Nat.mul_left_comm];exact Nat.dvd_mul_right _ _

theorem dimensions (v : Word) (g : w.length=v.length) :
    pace P w=pace P v ∧ opening P w h (cycles P w h)=opening P v h (cycles P v h) ∧
      due P w h (cycles P w h)=due P v h (cycles P v h) := by
  have p : pace P w=pace P v := by unfold pace Seal.period Seal.order Seal.radius Seal.width;rw [g]
  have d : cycles P w h=cycles P v h := by unfold cycles;rw [p]
  have o : opening P w h (cycles P w h)=opening P v h (cycles P v h) := by
    rw [opening,opening,d,sameTime _ _ _ _ g]
  refine ⟨p,o,?_⟩
  rw [due,due,o,d]
  unfold station lengthAt cost
  rw [length _ _ _ _ g]

theorem moving (j : Nat) (a : live (program P) w (j+1)) :
    let q := board P w h
    (∀k v,parse q.runner (raw (program P)).length (frame (row P w h) (q.visit j)) k v=true ↔
      j=k ∧ v=HiddenTile.Ivy.Fifo.line (program P) w j) ∧
    ∃s,0<s ∧ (∀d,Move q.runner (shape (program P)) (frame (row P w h) (q.visit j)) d ↔ d=s) ∧
      q.visit j+pace P w*s=q.visit (j+1) := by
  intro q
  rw [installed]
  obtain ⟨s,g,e,t,_⟩ := q.advance j a
  exact ⟨(q.parseAt j (fun i l => a i (Nat.lt_succ_of_lt l))).2,s,g,e,t⟩

theorem localAlarm : alarm (row P w h) ↔ window P w h := by
  rw [installed]
  exact detects P w w h (cycles P w h)

theorem quiet (g : ¬window P w h) : Quiet (trace (row P w h) 2) := by
  rw [installed]
  exact ((calibration P w w h (cycles P w h)).2.2 g).1

theorem hit (g : window P w h) :
    Hit (trace (row P w h) 2) (due P w h (cycles P w h)) := by
  rw [installed]
  exact ((calibration P w w h (cycles P w h)).2.1 g).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
