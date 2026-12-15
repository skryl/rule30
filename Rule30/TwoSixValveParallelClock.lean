import Rule30.TwoSixValveParallelReady

/-!
Supply one Rule 30 observation at the root of the line. The
timing semantics agree with all existing occurrence detectors,
including the scanner, warmup gates and writer.
-/
namespace Rule30.Two.Six.Valve.Learn.Parallel
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)

structure Rack where
  anchor : Bool
  stages : Line

def storage (w : Nat) := if w=0 then 0 else 1+3*(w-1)

def start (w : Nat) (y : Bool) : Rack :=
  ⟨if w=0 then false else y,fun _ => off⟩

def update (w : Nat) (r : Rack) (y : Bool) : Rack × Bool :=
  if w=0 then (r,true) else
    let e := y == r.anchor
    (⟨r.anchor,step (w-1) r.stages e⟩,answer (w-1) r.stages e)

def run (x : Tape) (w a : Nat) : Nat → Rack × Bool
  | 0 => (start w (x a),true)
  | t+1 => update w (run x w a t).1 (x (a+t+1))

def clocked (x : Tape) (w a t : Nat) := (run x w a t).2

theorem empty (x : Tape) (a t : Nat) : run x 0 a t=(start 0 false,true) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem synchronized (x : Tape) (k a t : Nat) :
    run x (k+1) a t=(⟨x a,line (same x a) k t⟩,ring x k a t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    change (Rack.mk (x a) (line (same x a) k (t+1)),
      answer k (line (same x a) k t) (same x a t))=_
    rw [immediate]
    rfl

theorem equivalent : clocked=clock := by
  funext x w a t
  cases w with
  | zero => rw [clocked,empty];rfl
  | succ k => rw [clocked,synchronized];rfl

theorem returns {s : Board} (h : Calibrated s) (w a t : Nat) :
    clocked (Pipe.live s (s.tap (w-1))) w a t=true ↔ 2^w∣t := by
  rw [equivalent,clock_exact h]

theorem bounded (x : Tape) (w a t i : Nat) (l : w-1≤i) :
    (run x w a t).1.stages i=off := by
  cases w with
  | zero => rw [empty];rfl
  | succ k => rw [synchronized];exact finite _ _ _ _ l

theorem three_lines (d w : Nat) :
    storage d+storage w+storage (w-1)≤3*(d+2*w) := by
  unfold storage
  split <;> split <;> split <;> omega

theorem suppressed {x y : Tape} {w a t : Nat} (h : 0<w)
    (g : clocked x w a (t+1)=true) (same : y a=x a)
    (flip : y (a+t+1)≠x (a+t+1)) : clocked y w a (t+1)=false := by
  rw [equivalent] at g ⊢
  exact Learn.suppressed h g same flip

end Rule30.Two.Six.Valve.Learn.Parallel
