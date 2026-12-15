import Rule30.TwoSixRailMark

/-!
An exact decision clock for the early branch. The clock uses only
the live table, label, first digit and end address. At its endpoint
the final label itself is physically present. There is no obligation
to send the rest of that record before the detector can succeed.
-/
namespace Rule30.Two.Six.Rail.Early
open Ray (Table Label)
open Log (history address)
open Arithmetic (Agree)

variable {m : Nat} (p : Table m) (c : Ray.State m) (n : Nat)

def here := (install (Log.input p c)).after (date p c n)
def destination := (iterateSource (Finite.step p) (Finite.initial c) (n+1)).1
def offset := address (Ray.ROM.length m) (history p (Finite.initial c) n).length
def precision := offset p c n+size (destination p c n)

def margin := 1+max (radius (Log.input p c).length)
  (max (n+1) (depth (Log.input p c) (precision p c n-1)))

def tick (d : Nat) := date p c n+announce (here p c n)+2^(precision p c n)*d

theorem duration :
    announce (here p c n)=wait (here p c n) (offset p c n) (destination p c n) := by
  have h := (live p c).trajectory n
  rw [←orbit] at h
  rw [destination,Log.next_step]
  exact local_choice h (held p c n)

theorem bound : date p c n<tick p c n 0 ∧ tick p c n 0<date p c n+2^(precision p c n) := by
  have h := limits (held p c n) (destination p c n)
  rw [tick,duration,Nat.mul_zero,Nat.add_zero]
  exact ⟨Nat.lt_add_of_pos_right h.1,Nat.add_lt_add_left h.2 _⟩

variable {v : List Bool}

theorem copied (d : Nat)
    (h : Window (run (encoder.row (Log.input p c)) (tick p c n d)) v)
    (g : margin p c n≤v.length) :
    Agree (precision p c n) (clip v).read
      ((here p c n).after (announce (here p c n))).read := by
  intro j b
  unfold margin at g
  rw [h.raw (by unfold radius at g;omega)
    (by omega : depth (Log.input p c) (precision p c n-1)<v.length) (by omega : j≤precision p c n-1)]
  rw [tick,←Log.after_add,Log.keep ((calibrated _).after _) b,←Log.after_add]
  rfl

theorem emitted (d : Nat)
    (h : Window (run (encoder.row (Log.input p c)) (tick p c n d)) v)
    (g : margin p c n≤v.length) :
    let w := Log.cell (clip v) (Ray.ROM.length m)
    let j := (history p (Finite.initial c) n).length
    w j=6 ∧ Pilot.Cone.label m w j=destination p c n := by
  have e := copied p c n d h g
  rw [duration] at e
  exact marker _ (displayed (held p c n) (destination p c n) e).2

theorem accepted (stop : p (destination p c n)=.halt) (d : Nat)
    (h : Window (run (encoder.row (Log.input p c)) (tick p c n d)) v)
    (g : margin p c n≤v.length) : observe v=true := by
  have e := copied p c n d h g
  rw [duration] at e
  have f := (displayed (held p c n) (destination p c n) e).1
  have a := emitted p c n d h g
  unfold margin radius at g
  refine by_route p c (n+1) stop (h.recovered (by unfold radius;omega)) (by omega) (by omega) ?_
  apply extend f
  rw [Nat.zero_add]
  exact a

end Rule30.Two.Six.Rail.Early
