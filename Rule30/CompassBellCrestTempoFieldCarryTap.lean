import Rule30.CompassBellCrestTempoFieldCarryChoralTests

/-! The two actual raw taps can be toggled separately or together.
Each diagnostic is an ordinary run except for the specified toggles. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Fir (view)

def trace (x : Row) (k : Nat) (e f : Bool) (i : Nat) :=
  let p := period*k+8614
  let a := Recur.gate x k 0
  if i<p then run x i
  else if i<p+delay a then run (Carry.first (run x p) (-8696) e) (i-p)
  else run (Carry.next (run x p) (-8696) a e f) (i-(p+delay a))
def send (x : Row) (e f : Bool) :=
  run (Carry.next (run x 8614) (-8696) (x 0) e f) (568-delay (x 0))
def release (x : Row) := view (run x 2) (-8697)

variable {x y : Row} {k t : Nat} {m : Menu} {a b : Bool}

theorem earlier (e f : Bool) (h : t<period*k+8614) :
    trace x k e f t=run x t := by rw [trace,if_pos h]

theorem past (x : Row) (k : Nat) (e f : Bool) (i : Nat) :
    trace x k e f (period*k+9182+i)=run (send (Recur.gate x k) e f) i := by
  have d := Carry.date (Recur.gate x k 0)
  rw [trace,if_neg (by omega),if_neg (by omega),send,←run_add,
    Recur.gate,run_add x (period*k) 8614]
  unfold Recur.gate at d
  rw [show period*k+9182+i-(period*k+8614+delay (run x (period*k) 0))=
    568-delay (run x (period*k) 0)+i by omega]

theorem same (x : Row) (k : Nat) (e f : Bool) (l : period*k+9182≤t) (i : Nat) :
    trace x k e f (t+i)=run (trace x k e f t) i := by
  obtain ⟨n,h⟩ := Nat.exists_eq_add_of_le l
  rw [h,Nat.add_assoc,past,past,run_add]

theorem move (x : Row) (z j : Int) (e : Bool) :
    Duo.mark (view x z) j e=view (Duo.mark x (z+j) e) z := by
  funext i
  cases e
  · rfl
  simp [Duo.mark,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,view]

theorem translated (x : Row) (e f : Bool) :
    trial (depart x) 0 (x 0) e f=view (send x e f) (-7514) := by
  rw [trial,Carry.next,Carry.first,depart,Fir.view_run,←run_add,move,Fir.view_run,
    move,Fir.view_run,send,Carry.next,Carry.first,
    show (-7514:Int)+(0-1182+119)= -8696+119 by omega,
    show (-7514:Int)+(0-1182+115+↑(delay (x 0)))= -8696+115+↑(delay (x 0)) by omega]

theorem control (h : LeftEq x (Choral.cover b y)) (e f : Bool) :
    Recur.Guard (release (send x e f)) y (Recur.flip (Recur.result (x 0) b) e f) := by
  have p := primed h
  have r := (Recur.start p.1).output (lock _) e f
  rw [p.2.1,translated] at r
  obtain ⟨u,v⟩ := r
  rw [Recur.changed] at u
  have w : Recur.Guard (view (run (view (send x e f) (-7514)) 2) (-1183)) y
      (Recur.flip (Recur.result (x 0) b) e f) := Recur.guard v u
  have eq : view (run (view (send x e f) (-7514)) 2) (-1183)=release (send x e f) := by
    funext i
    rw [Fir.view_run,release,view,view,view]
    congr 1;omega
  rwa [eq] at w

theorem restored (x : Row) :
    Oak.drive.exit (release x)=run x (period-9182) := by
  funext i
  rw [Guarded.Tile.exit,Guarded.after,Rotor.Front.shift,Ruler.frame,
    Oak.duration.1,Oak.duration.2,release,Fir.view_run,view,←run_add]
  congr 1;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
