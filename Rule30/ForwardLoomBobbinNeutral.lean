import Rule30.ForwardLoomBobbinExitRead

/-! The possible contents of a region that keeps the write position
unchanged at each sweep and uses fewer than five shifting highs.
The region may straddle any cut in a plate. Its cut follows the
descendants of the original prefix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
open Action (act below)
open Counter.Exit (trace trace_eq)
set_option Elab.async false

def Quiet : Tape → Tape → Prop
  | [],_ => True
  | p::s,w =>
    (send p w).write=p ∧ w.count 3<5 ∧ Quiet s (send p w).ones

def safe (r : Digit) : Tape → Bool
  | [] => true
  | p::s => r != 3 && (put p r).all (fun c => safe c s)

def thin (s : Tape) :=
  !safe 4 s && (if safe 0 s then !safe 1 s && !safe 2 s else !safe 1 s || !safe 2 s)

def dead (s : Tape) := !(safe 0 s || safe 1 s || safe 2 s || safe 4 s)

def check (test : Tape → Bool) (s : Tape) : Tape → Bool
  | [] => test s
  | r::u => test s && check test (trace s [r]) u

def route (i : Index) : Nat → Tape
  | 0 => []
  | n+1 => phi i :: route (i+1) n

theorem cut {test : Tape → Bool} {s x y : Tape} (h : check test s (x++y)=true) :
    test (act x s)=true := by
  induction x generalizing s with
  | nil =>
    rw [Action.none]
    cases y with
    | nil => exact h
    | cons r y => exact (Bool.and_eq_true_iff.mp h).1
  | cons r x ih =>
    rw [List.cons_append,check,Bool.and_eq_true,trace_eq] at h
    rw [show r::x=[r]++x from rfl,Action.append]
    exact ih h.2

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
