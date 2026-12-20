import Rule30.LampStopBorrowScriptLive
import Rule30.GridRevisitPhaseForkWakeSubtractRoute

/-!
Couple the delayed wake to an entire mixed script, in absolute Rule 30
coordinates. The western preparation is independent of both the wake
bit and the delay multiplier. The delay progression depends on width.
-/
namespace Rule30.LampStop.Borrow.Signal
open Ruler (frame)
open HiddenTile.Relay (put)
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
open Script (Job code ticks value)

private theorem shifted (x : Row) (t n : Nat) (i : Int) :
    run (frame x t) n i=run (run x t) n (i+t) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1+t=i+t-1 by omega,show i+1+t=i+t+1 by omega]

theorem translate {x : Row} {j : Int} {g : Bool} {t : Nat} {v : List Digit}
    (h : Port (frame x t) j g v) : Port (run x t) (j+t) g v := by
  have e (i : Int) (n : Nat) : readAt (frame x t) i n=readAt (run x t) (i+t) n := by
    rw [readAt,readAt,shifted,shifted]
    congr 2 <;> omega
  constructor
  · intro n l
    rw [show j+t-1=j-1+t by omega,←e,h.data n l]
  rw [show j+t+1=j+1+t by omega,←e,h.live]

def source (a m : Nat) (v : List Job) (g : Bool) := Delay.Route.source a m (code v) g
def date (a m : Nat) (v : List Job) := Delay.Route.date a m (code v)
def start (a m : Nat) (v : List Job) := Delay.Route.ray+↑(date a m v)

theorem timing (a m : Nat) (v : List Job) :
    date a m v=55332+36720*(a+2^(2*ticks v)*m) := by
  simp only [date,Delay.Route.date,Delay.Route.index,Script.size]

theorem fixed (a m r : Nat) (v : List Job) (g d : Bool) (i : Int) (l : i<Delay.Route.ray) :
    source a m v g i=source a r v d i :=
  Delay.Route.fixed a m r (code v) g d i l

theorem release (a m : Nat) (v : List Job) (g : Bool) :
    ∃i, Delay.Route.idle a (code v) g i=true ∧
      put (Delay.Route.idle a (code v) g) i false=source a m v g :=
  ⟨_,Delay.Route.release a m (code v) g⟩

theorem active (a m : Nat) (v : List Job) (g : Bool) :
    Port (run (source a m v g) (date a m v)) (start a m v) g (code v) :=
  translate (Delay.Route.ready a m (code v) g)

theorem suffix (a m : Nat) (u v : List Job) (g : Bool) :
    Port (run (source a m (u++v) g) (date a m (u++v)+ticks u))
      (start a m (u++v)-↑(ticks u)) (value g u) (code v) := by
  rw [run_add]
  exact Script.reach (active a m (u++v) g)

theorem subtraction (a m : Nat) (u v : List Job) (g : Bool) (w : List Bool) :
    let s := u++.sub w::v
    Written (run (source a m s g) (date a m s+ticks u))
      (start a m s-↑(ticks u)) 3 1 (value g u) w :=
  (Script.subtract (suffix a m u (.sub w::v) g)).1

theorem read (a m : Nat) (v : List Job) (g : Bool) :
    run (source a m v g) (date a m v+ticks v) (start a m v-↑(ticks v)+1)=value g v := by
  rw [run_add];exact Script.final (active a m v g)

end Rule30.LampStop.Borrow.Signal
