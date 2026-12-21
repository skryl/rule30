import Rule30.ComplexityBoundaryOverlap

/-!
No copy requirement. At two cuts with eventually clocked histories
on the chosen interval the last error cannot move to a later date
if the common interval is long enough. In particular this also rules
out isolated changes of the entry marker's type.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
set_option Elab.async false
set_option maxHeartbeats 2500000

namespace Field.Lift.Border
variable {x : Row} {r w t l m p q : Nat} {a b : Ray}

/-- Exactly m recent clock ticks, immediately preceded by a nonclock trit. -/
structure Recent (x : Row) (r t : Nat) (a : Ray) (m : Nat) : Prop where
  valid : m≤t
  signal : Same (past x r t) a m
  error : past x r t m ≠ a m

theorem monotone (v : 0<p) (u : 0<q) (h : Cycle a p) (g : Cycle b q)
    (up : Recent x r t a l) (down : Recent x (r+w) t b m)
    (size : p*2^w+q≤m) : l≤m := by
  by_cases f : l≤m
  · exact f
  have z := trains (w:=w) (by have := up.valid;omega : l≤t+1)
    (by omega) h v g u up.signal (fun i k => down.signal i (by omega))
  exact False.elim (down.error (z m (by omega)))

def phase (p : Nat) : Ray := fun i => clock (i+p)

theorem synchronise (p i : Nat) :
    phase p (i+(12-p%12)%12)=clock i := by
  unfold phase clock
  rw [show (i+(12-p%12)%12+p)%12=i%12 by omega]

theorem align (e : Same (past x r t) (phase p) l) (k : Nat) :
    Same (past x r (t-k)) (phase (k+p)) (l-k) := by
  intro i f
  have y := e (i+k) (by omega)
  rw [past,phase,show t-(i+k)=t-k-i by omega,Nat.add_assoc i k p] at y
  exact y

theorem qThrough (s : l≤t+1) (e : 47*w+22+(12-p%12)%12≤l)
    (first : Same (past x r t) (phase p) l)
    (last : Same (past x (r+w) t) (phase q) (47*w+22+(12-p%12)%12)) :
    Same (past x (r+w) t) (phase q) l := by
  let k := (12-p%12)%12
  have a : phase (k+p)=clock := by
    funext j
    exact (congrArg clock (Nat.add_assoc j k p).symm).trans (synchronise p j)
  have b := align first k
  rw [a] at b
  have c := align last k
  rw [show 47*w+22+(12-p%12)%12-k=47*w+22 by unfold k;omega] at c
  have d := qTrain (w:=w) (q:=k+q) (by omega : l-k≤t-k+1)
    (by unfold k;omega) b c
  intro i f
  by_cases y : i<k
  · exact last i (by unfold k at y;omega)
  have z := d (i-k) (by omega)
  dsimp only at z
  rw [past,show t-k-(i-k)=t-i by omega,show i-k+(k+q)=i+q by omega] at z
  exact z

theorem qMonotone (up : Recent x r t (phase p) l)
    (down : Recent x (r+w) t (phase q) m) (size : 47*w+33≤m) : l≤m := by
  by_cases f : l≤m
  · exact f
  have z := qThrough (w:=w) (q:=q) (by have := up.valid;omega : l≤t+1)
    (by omega) up.signal (fun i k => down.signal i (by omega))
  exact False.elim (down.error (z m (by omega)))

end Field.Lift.Border
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
