import Rule30.GridRevisitMajorityHigherShiftStoreLogic
import Rule30.LampStopBorrowScript

/-!
The oscillator's actual break flag can undergo any finite script
of serial subtractions and Boolean instructions before the protected
register receives it. The unchanged western stream at the last
instruction is exactly the desired entrance to that register.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit.Wake (site)
open Arithmetic (Tape)
open Diagonal.Packets (readAt)
open Word (Line Route emits duration)
open LampStop.Borrow (Port finish_read)
open LampStop.Borrow.Script (Job ticks code value size script_finish)
set_option maxHeartbeats 1200000
set_option Elab.async false

def supply (q : List Job) (f : Diagonal.Tape) : Diagonal.Tape := fun j=>
  if g : j<(code q).length then (code q)[j] else f (j-(code q).length)

def release (t r : Nat) (w : List Bool) (q : List Job) := t+duration r w+ticks q+1
def origin (t i : Nat) := site i-1-↑t
def answer (b : Bool) (w : List Bool) (q : List Job) := value (emits w b) q
def jobs (n i m : Nat) (v : Tape) (q : List Job) :=
  supply q (stock n i v (lag n i m))
def image (t r : Nat) (w : List Bool) (q : List Job) (i m : Nat) (v : Tape) :=
  Word.image r w (jobs (release t r w q) i m v q)
def Wired (x : Row) (t : Nat) (b : Bool) (r : Nat) (w : List Bool) (q : List Job)
    (i m : Nat) (v : Tape) :=
  Route (run x t) (origin t i) b r w (jobs (release t r w q) i m v q)

variable {x : Row} {p : Int} {t r i m : Nat} {w : List Bool} {q : List Job}
    {v : Tape} {f : Diagonal.Tape} {b : Bool}

theorem regular (h : Line x p (false,b) (supply q f)) : Port x p b (code q) := by
  refine ⟨?_,by simpa [readAt,run] using h.pair⟩
  intro j e
  rw [Nat.zero_add,h.supply,supply,dif_pos e]

theorem runScript (h : Line x p (false,b) (supply q f)) :
    Line (run x (ticks q)) (p-↑(ticks q)) (false,value b q) f := by
  constructor
  · have a := regular h
    have e := finish_read a.data a.live
    rw [size,script_finish,readAt,
      show p+1-↑(ticks q)-1=p-↑(ticks q) by omega,
      show p+1-↑(ticks q)=p-↑(ticks q)+1 by omega] at e
    exact e
  funext k
  rw [show p-↑(ticks q)-1=p-1-↑(ticks q) by omega,
    LampStop.Borrow.later,h.supply,supply,dif_neg (by rw [size];omega),size,Nat.add_sub_cancel_left]

theorem Wired.actual (h : Wired x t b r w q i m v) :
    let a := t+duration r w
    Port (run x a) (origin a i) (emits w b) (code q) := by
  have e := Route.endAt h
  rw [←run_add,show origin t i-↑(duration r w)=origin (t+duration r w) i by unfold origin;omega] at e
  exact regular e

theorem Wired.serve (h : Wired x t b r w q i m v) :
    Serving x (release t r w q) i m v (answer b w q) := by
  have e := runScript (Route.endAt h)
  rw [←run_add,←run_add,←Nat.add_assoc,show origin t i-↑(duration r w)-↑(ticks q)=
    site i-1-↑(t+duration r w+ticks q:Nat) by unfold origin;omega] at e
  exact put e

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
