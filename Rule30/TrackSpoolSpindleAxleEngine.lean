import Rule30.TrackSpoolSpindleAxleCause

/-!
The Ruler engine here is the generated orbit in translated moving
coordinates. Both signal values and all words of the same shape use
one clock bound. No periodicity of the whole infinite row is assumed.
-/
namespace Rule30.TrackSpool.Spindle.Axle
open Ruler (frame Engine)
set_option maxHeartbeats 900000
set_option maxRecDepth 5400

def view (x : Row) (j : Int) : Row := fun i => x (j+i)
def width (j : Int) (L : Nat) := (↑L-j).toNat
def period (j : Int) (L : Nat) := 2^width j L

variable {x : Row} {j : Int} {L : Nat} {b : Bool}

theorem focus (x : Row) (j : Int) (t : Nat) :
    frame (view x j) t = view (frame x t) j := by
  funext i
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin]
  | succ t ih =>
    rw [HiddenTile.advance,ih,ih,ih]
    unfold view
    rw [HiddenTile.advance,Int.add_assoc j i 1,Int.add_assoc j i 2]

theorem absolute (x : Row) (j : Int) (t u : Nat) (i : Int) :
    frame (view (frame x t) j) u i = run x (t+u) (j+i+↑(t+u:Nat)) := by
  rw [focus,view,←Ruler.add,frame]

theorem Launch.near (h : Launch x j L b) : Ready (view x j) 0 b := by
  constructor
  · intro k i l
    rw [view,show j+(0-20*(↑k+1)+↑i)=j-20*(↑k+1)+↑i by omega]
    exact h.1.tape k i l
  intro i l
  rw [view,Int.zero_add]
  exact h.1.reg i l

theorem Launch.blank (h : Launch x j L b) : Pulse.Blank (view x j) ↑(width j L) := by
  intro i l
  exact h.2 _ (by unfold width at l;omega)

theorem Launch.repeat (h : Launch x j L b) (d t k : Nat) (i : Int) (l : -(d:Int)≤i) :
    frame (view x j) (t+Pulse.delay (width j L) d*k) i = frame (view x j) t i := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (Rule30.Pulse.periodic h.blank _ _ i l).trans ih

def Launch.engine (h : Launch x j L b) : Engine where
  x := view x j
  period := period j L
  delay := 0
  flag := b
  fast := Nat.pow_pos (by decide)
  reset := by
    intro i l
    have a := h.repeat 0 0 12 i (by omega)
    rw [Pulse.delay,Nat.add_zero,Nat.zero_add,Nat.mul_comm,Ruler.origin] at a
    exact a
  left := h.near.tape
  launch := h.near

theorem Launch.spacing (h : Launch x j L b) (i : Nat) :
    h.engine.spacing i=12*Pulse.delay (width j L) i := by
  rw [Pulse.delay,Nat.pow_add]
  rfl

theorem Launch.read (h : Launch x j L b) (i m : Nat) :
    let e := h.engine
    frame x (e.spacing i*m+e.meet (e.tap i)) (j+e.fromSite i)=(b ^^ decide (m%2=1)) := by
  have a := h.engine.xor_read i m
  change frame (view x j) _ _=_ at a
  rw [focus] at a
  exact a

end Rule30.TrackSpool.Spindle.Axle
