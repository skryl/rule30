import Rule30.TrackSpoolSpindleWatchIdle

/-!
The first turns are autonomous. The arrival replaces the last
toggle by an exclusive-or with the value of the live register.
The two most western rays still present a known boundary until then.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread (Before Register)
open Ruler (frame)
open HiddenTile (Strip)
open Quotient.Delay.Select (advance)
set_option maxHeartbeats 5500000
set_option maxRecDepth 4500

def time (i : Nat) := 6+96*i
def due (k : Nat) := time k+78
def turn (a : Bool) : Nat → Bool
  | 0 => a
  | i+1 => !turn a i
def contact (a : Bool) (k : Nat) (t : Nat) :=
  if t<due k then layer 0 (load a) t%4 else advance (armed (turn a k)) (t-due k)%4

structure Ready (x : Row) (j : Int) (a b : Bool) (k : Nat) : Prop where
  first : Strip x (j-34) 34 (load a)
  quiet : Before x j 0 (due k)
  pulse : Register (frame x (due k)) j b

variable {x : Row} {j : Int} {a b : Bool} {i k : Nat}

theorem Ready.visit (h : Ready x j a b k) (l : i≤k) :
    Strip (frame x (time i)) (j-34) 34 (page (turn a i)) := by
  induction i with
  | zero =>
    have u := idle h.first (clock a).1 h.quiet (u:=6) (by unfold due time;omega)
    rw [(clock a).2.2.2.2.1] at u
    exact u
  | succ i ih =>
    have f := later h.quiet (p:=6) (u:=time i) (s:=96)
      (by unfold time;omega) (by unfold due time;omega)
    have u := idle (ih (by omega)) (clock _).2.1 f (Nat.le_refl 96)
    rw [(clock _).2.2.2.2.2.1,←Ruler.add] at u
    rw [show time (i+1)=time i+96 by unfold time;omega,turn]
    exact u

theorem Ready.read (h : Ready x j a b k) (l : i≤k) :
    X (frame x (time i)) (j-34) (turn a i) :=
  (h.visit l).trim (by decide) (clock _).2.2.2.1

theorem Ready.input (h : Ready x j a b k) :
    Strip (frame x (due k)) (j-34) 34 (armed (turn a k)) := by
  have f := later h.quiet (p:=6) (u:=time k) (s:=78)
    (by unfold time;omega) (Nat.le_refl _)
  have u := idle (h.visit (Nat.le_refl _)) (clock _).2.1 f (Nat.le_refl 78)
  rw [(clock _).2.2.2.2.2.2,←Ruler.add] at u
  exact u

theorem Ready.emit (h : Ready x j a b k) :
    X (frame x (time (k+1))) (j-34) (turn a k ^^ b) := by
  rw [show time (k+1)=due k+18 by unfold due time;omega,Ruler.add]
  exact release h.input h.pulse

theorem Ready.boundary (h : Ready x j a b k) (t : Nat) (l : t<time (k+1)) :
    Strip (frame x t) (j-34) 2 (contact a k t) := by
  rw [contact]
  split
  · exact (idle h.first (clock a).1 h.quiet (u:=t) (by omega)).trim (by decide) rfl
  have g := shield h.input h.pulse (t-due k) (by unfold due time at *;omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at g
  exact g

end Rule30.TrackSpool.Spindle.Watch
