import Rule30.CompassBellCrestTempoFieldCarryRecurMark

/-! Toggle either, both or neither of the two actual raw Queue
taps on turn k. The second date is the unedited date of that launch.
The modified copy then proceeds under ordinary Rule 30 forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Rule30.HiddenTile
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Fir (view)

def trace (x : Row) (k : Nat) (e f : Bool) (i : Nat) :=
  let p := period*k+1100
  let a := gate x k 0
  if i<p then run x i
  else if i<p+delay a then run (Carry.first (run x p) (-1182) e) (i-p)
  else run (Carry.next (run x p) (-1182) a e f) (i-(p+delay a))
def flip (s e f : Bool) := (s^^e)^^f
def send (x : Row) (e f : Bool) := trial x 0 (x 0) e f
def release (x : Row) := view (run x 7516) (-8697)

variable {x y : Row} {k t : Nat} {m : Menu} {a b : Bool}

theorem fixed (e f : Bool) (h : t<period*k+1100) :
    trace x k e f t=run x t := by rw [trace,if_pos h]

theorem past (x : Row) (k : Nat) (e f : Bool) (i : Nat) :
    trace x k e f (period*k+1668+i)=run (send (gate x k) e f) i := by
  have d := date (gate x k 0)
  rw [trace,if_neg (by omega),if_neg (by omega),send,trial,←run_add,
    gate,run_add x (period*k) 1100]
  rw [show (0:Int)-1182= -1182 by omega]
  unfold gate at d
  rw [show period*k+1668+i-(period*k+1100+delay (run x (period*k) 0))=
    568-delay (run x (period*k) 0)+i by omega]

theorem same (x : Row) (k : Nat) (e f : Bool) (l : period*k+1668≤t) (i : Nat) :
    trace x k e f (t+i)=run (trace x k e f t) i := by
  obtain ⟨n,h⟩ := Nat.exists_eq_add_of_le l
  rw [h,Nat.add_assoc,past,past,run_add]

theorem control (h : LeftEq x (cover b y)) (e f : Bool) :
    Guard (release (send x e f)) y (flip (result (x 0) b) e f) := by
  obtain ⟨u,v⟩ := (start h).output (lock _) e f
  rw [changed] at u
  have w : Guard (view (run (send x e f) 2) (-1183)) (coast y)
      (flip (result (x 0) b) e f) := guard v u
  have g := dispatch w
  have eq : view (run (view (run (send x e f) 2) (-1183)) 7514) (-7514)=
      release (send x e f) := by
    funext i
    rw [Fir.view_run,←run_add,release,view,view,view]
    congr 1;omega
  rwa [eq] at g

theorem restored (x : Row) :
    Oak.drive.exit (release x)=run x (period-1668) := by
  funext i
  rw [Guarded.Tile.exit,Guarded.after,Rotor.Front.shift,Ruler.frame,
    Oak.duration.1,Oak.duration.2,release,Fir.view_run,view,←run_add]
  congr 1;omega

theorem flipResult (a b e f : Bool) :
    result (flip a e f) b=flip (result a b) e f := by
  cases a <;> cases b <;> cases e <;> cases f <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
