import Rule30.TwoSixValveObserve

/-!
Measure the early branch from the actual reply and continuation.
It coincides with the earliest aligned emission and yields a
sound halt witness before the next record need ever be completed.
-/
namespace Rule30.Two.Six.Valve
open Ray (Table)
open Ray.Field (Board)
open Log (history)
open Rail (Window depth radius clip)
open Rail.Early (precision offset destination wait limits displayed marker extend)
open Arithmetic (Agree)

def announce (s : Board) (m : Nat) :=
  (plan s m).elapsed+(plan s m).duration (signal s m)

theorem same_time {m : Nat} {s : Board} {p : Table m} {z : Log.Entry m}
    (h : Log.Loaded s p z) (a : Head s) : announce s m=Rail.Early.announce s := by
  have r := display_eq h a
  rw [display,h.arity,Plan.physical,signal,Log.after_add] at r
  have k := congrArg Board.width r
  simp only [Board.after] at k
  unfold announce signal Board.after
  omega

variable {m : Nat} (p : Table m) (c : Ray.State m) (n : Nat)

def margin := 1+max (radius (padded (Log.input p c)).length)
  (max (n+1) (depth (padded (Log.input p c)) (precision p c n-1)))

def tick (d : Nat) := date p c n+announce (here p c n) m+2^(precision p c n)*d

theorem duration :
    announce (here p c n) m=wait (here p c n) (offset p c n) (destination p c n) := by
  have h := ready p c n
  rw [same_time h (available p c n),destination,Log.next_step]
  exact Rail.Early.local_choice h (held p c n)

theorem bound : date p c n<tick p c n 0 ∧ tick p c n 0<date p c n+2^(precision p c n) := by
  have h := limits (held p c n) (destination p c n)
  rw [tick,duration,Nat.mul_zero,Nat.add_zero]
  exact ⟨Nat.lt_add_of_pos_right h.1,Nat.add_lt_add_left h.2 _⟩

variable {v : List Bool}

theorem copied (d : Nat)
    (h : Window (run (Rail.encoder.row (padded (Log.input p c))) (tick p c n d)) v)
    (g : margin p c n≤v.length) :
    Agree (precision p c n) (clip v).read
      ((here p c n).after (announce (here p c n) m)).read := by
  intro j b
  unfold margin at g
  rw [h.raw (by unfold radius at g;omega)
    (by omega : depth (padded (Log.input p c)) (precision p c n-1)<v.length) (by omega : j≤precision p c n-1)]
  rw [tick,←Log.after_add,Log.keep ((Rail.calibrated _).after _) b,←Log.after_add]
  rfl

theorem emitted (d : Nat)
    (h : Window (run (Rail.encoder.row (padded (Log.input p c))) (tick p c n d)) v)
    (g : margin p c n≤v.length) :
    let w := Log.cell (clip v) (Ray.ROM.length m)
    let j := (history p (Finite.initial c) n).length
    w j=6 ∧ Pilot.Cone.label m w j=destination p c n := by
  have e := copied p c n d h g
  rw [duration] at e
  exact marker _ (displayed (held p c n) (destination p c n) e).2

theorem accepted (stop : p (destination p c n)=.halt) (d : Nat)
    (h : Window (run (Rail.encoder.row (padded (Log.input p c))) (tick p c n d)) v)
    (g : margin p c n≤v.length) : observe v=true := by
  have e := copied p c n d h g
  rw [duration] at e
  have f := (displayed (held p c n) (destination p c n) e).1
  have a := emitted p c n d h g
  unfold margin radius at g
  refine by_route p c (n+1) stop (reload (h.recovered (by unfold radius;omega))) (by omega) (by omega) ?_
  apply extend f
  rw [Nat.zero_add]
  exact a

end Rule30.Two.Six.Valve
