import Rule30.ClockRecurrenceTurn

/-!
Arbitrarily many tests on one row. A diagnostic edit at a running
flag replaces the input of the remaining computation. Both paths
use exactly the same subsequent spacetime coordinates.
-/
namespace Rule30.ClockRecurrence
open ClockPipeline (change)
open ClockAlarm (shift)
open Ruler (frame)

def Total (p : Stream) := ∀ k b, (p k).Valid b

def value (p : Stream) (k : Nat) : Nat → Bool → Bool
  | 0, b => b
  | n+1, b => value p (k+1) n ((p k).answer b)

def site (p : Stream) (k n : Nat) : Int := ↑(time p k n)-↑(distance p k n)

def move (p : Stream) (k n : Nat) (x : Row) :=
  turn x (time p k n) (distance p k n)

theorem moved (p : Stream) (k n : Nat) (x : Row) :
    move p k n x=shift (run x (time p k n)) (site p k n) := by
  funext i
  unfold move turn shift frame site
  congr 1
  omega

variable {p : Stream} {k : Nat} {x : Row}

theorem Loaded.run (h : Loaded p k x) (a : Total p) (n : Nat) :
    Loaded p (k+n) (move p k n x) ∧ move p k n x 0=value p k n (x 0) := by
  induction n generalizing x k with
  | zero =>
    have e : move p k 0 x=x := by
      funext i
      simp only [moved,time,site,distance,shift,Int.natCast_zero,Int.sub_zero,Int.add_zero,run]
    rw [e,value]
    exact ⟨h,rfl⟩
  | succ n ih =>
    obtain ⟨l,r⟩ := h.advance (a k _)
    have w := ih l
    rw [r,show k+1+n=k+(n+1) by omega] at w
    rw [move,time,distance,turn_add,value]
    exact w

theorem sample (a : Total p) (k n : Nat) (b : Bool) :
    run (seed p k b) (time p k n) (site p k n)=value p k n b := by
  have e := ((init p k b).run a n).2
  simpa only [moved,shift,Int.zero_add,seed,if_true] using e

theorem changed (a : Total p) (k n m : Nat) (b : Bool) :
    let t := time p k n
    let j := site p k n
    let y := change (run (seed p k b) t) j
    run y (time p (k+n) m) (site p (k+n) m+j) =
      value p (k+n) m (!(value p k n b)) := by
  obtain ⟨l,r⟩ := (init p k b).run a n
  have w := (l.edit.run a m).2
  have q : change (move p k n (seed p k b)) 0=
      shift (change (run (seed p k b) (time p k n)) (site p k n)) (site p k n) := by
    funext i
    simp only [moved,shift,change,show i+site p k n=site p k n ↔ i=0 by omega]
  have d : change (move p k n (seed p k b)) 0 0= !value p k n (seed p k b 0) := by
    rw [change,if_pos rfl,r]
  rw [d,moved,q,shift,Int.zero_add,ClockAlarm.translate] at w
  simpa only [seed,if_true] using w

end Rule30.ClockRecurrence
