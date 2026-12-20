import Rule30.TrackSpoolForecastFixed
import Rule30.LampStopMask

/-!
A single fixed detector at sites -6 through 1. Each operation
gets its own physical board in this theorem. An alarm on one of
these boards is equivalent to halting of the source. The next
installation is external, with no claim of autonomous recurrence.
-/
namespace Rule30.TrackSpool.Forecast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track LampStop TritLatch
open Herald (strip)
set_option Elab.async false
set_option maxHeartbeats 680000

def key (i : Nat) := decide (i=162321)
def code := Mask.code Track.Fixed.P key true
def board (u : Word) := code.row (strip u)
def date (l : Nat) := Mask.date Track.Fixed.P (Herald.count l)

theorem singleton (z : Word) : (¬Mask.clear key z) ↔ z[162321]?=some true := by
  simp [Mask.clear,key]

theorem train (u : Word) (t : Nat) :
    pulse.fires (run (board u) t) ↔ date u.length≤t ∧ (t-date u.length)%17=0 ∧
      (strip u)[162321]?=some true := by
  rw [board,code,Mask.train,Herald.count_eq,date,if_pos rfl,singleton]

theorem detects (u : Word) :
    pulse.eventually (board u) ↔ (strip u)[162321]?=some true :=
  (Mask.detects _ _ key true).trans (singleton _)

theorem literal {w : List Symbol} {u : Word} (g : Ready control w) (f : Front alphabet control w u) :
    pulse.eventually (board u) ↔ (Track.step control w)[0]?=some finalLetter := by
  rw [detects,←position]
  exact nextLetter _ _ (Weave.Counter.Small.nonempty _) g f finalLetter

def supply (x n : Nat) := board (times Track.Fixed.P (word x) n)

theorem oneBoard {x i j : Nat} (h : pulse.eventually (supply x i))
    (g : pulse.eventually (supply x j)) : i=j :=
  once (x:=x) ((detects _).mp h) ((detects _).mp g)

theorem recognized {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    (∃n,pulse.eventually (supply (Universal.number p s) n)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←universal _ _]
  exact exists_congr fun _ => detects _

end Rule30.TrackSpool.Forecast
