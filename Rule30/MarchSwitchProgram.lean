import Rule30.MarchSwitchLine

/-! Feedback through a generated command cell. -/
namespace Rule30.MovingReel.March.Switch
open ForwardLoom.Braid (view view_run)
open Fifo (lane stream)
open Echo (Has)

def elapsed (p : Plan) : Nat → Nat
  | 0 => 52
  | n+1 => elapsed p n + time (p n)

def shift (p : Plan) : Nat → Nat
  | 0 => 26
  | n+1 => shift p n + distance (p n)

def frame (z : Row) (p : Plan) (n : Nat) := view (run z (elapsed p n)) (-(shift p n:Int))

def value (p : Plan) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | n+1 =>
    let u := value p a b n
    let v := (p n).op u.1 u.2
    (u.2 && v,!u.2 && v)

def arm (p : Plan) (n : Nat) (z : Row) :=
  sense (station (frame z p n) (12+2*(p n).delay)) (-1)

variable (p : Plan) (a b : Bool) (n : Nat)

theorem stepFrame (z : Row) : frame z p (n+1)=next (frame z p n) (p n) := by
  funext j
  rw [frame,frame,next,view_run,view,view,view,elapsed,shift,run_add]
  congr 1;omega

theorem recurrence : Ready (skip p n) (frame (boot p a b) p n)
    (value p a b n).1 (value p a b n).2 := by
  induction n with
  | zero =>
    rw [show skip p 0=p by funext j;simp [skip]]
    exact begin p a b
  | succ n ih =>
    rw [stepFrame,value,show skip p (n+1)=tail (skip p n) by funext j;simp [tail,skip,Nat.add_assoc]]
    exact ih.forward

theorem reads : lane (frame (boot p a b) p n) 1=(value p a b n).1 ∧
    lane (frame (boot p a b) p n) 2=(value p a b n).2 :=
  (recurrence p a b n).read

theorem generated :
    arm p n (boot p a b)=(!(p n).op (value p a b n).1 (value p a b n).2) := by
  have r := recurrence p a b n
  have g := (staged r.inPlace r.data).2.2
  have v := Duo.wait _ _ (p n).delay g.1 g.2
  rw [Echo.compose,List.length_replicate] at v
  exact (decoding v.1 v.2).1

theorem feedback :
    let x := frame (boot p a b) p n
    let y := frame (boot p a b) p (n+1)
    let d := arm p n (boot p a b)
    d=(!(p n).op (lane x 1) (lane x 2)) ∧
    lane y 1=(lane x 2 && !d) ∧ lane y 2=(!lane x 2 && !d) := by
  dsimp only
  have h := reads p a b n
  have g := reads p a b (n+1)
  rw [h.1,h.2,g.1,g.2,generated,value,Bool.not_not]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.MovingReel.March.Switch
