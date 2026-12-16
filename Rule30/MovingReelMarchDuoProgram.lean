import Rule30.MovingReelMarchDuoLine

/-!
Every instruction reads two actual sites, computes from them, writes
both next operands into storage and reads both back on one orbit.
-/
namespace Rule30.MovingReel.March.Duo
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
def value (p : Plan) (a b : Bool) := stream (fun j=>(p j).op) a b

variable (p : Plan) (a b : Bool) (n : Nat)

theorem output : value p a b (n+2)=(p n).op (value p a b n) (value p a b (n+1)) := by
  unfold value
  rw [stream.eq_3]

theorem stepFrame (z : Row) : frame z p (n+1)=next (frame z p n) (p n) := by
  funext j
  rw [frame,frame,next,view_run,view,view,view,elapsed,shift,run_add]
  congr 1;omega

theorem recurrence : Ready (skip p n) (frame (boot p a b) p n)
    (value p a b n) (value p a b (n+1)) := by
  induction n with
  | zero =>
    rw [show skip p 0=p by funext j;simp [skip]]
    exact begin p a b
  | succ n ih =>
    rw [stepFrame,output,show skip p (n+1)=tail (skip p n) by funext j;simp [tail,skip,Nat.add_assoc]]
    exact ih.forward

theorem reads : lane (frame (boot p a b) p n) 1=value p a b n ∧
    lane (frame (boot p a b) p n) 2=value p a b (n+1) :=
  (recurrence p a b n).read

theorem feedback :
    lane (frame (boot p a b) p (n+1)) 1=lane (frame (boot p a b) p n) 2 ∧
    lane (frame (boot p a b) p (n+1)) 2=
      (p n).op (lane (frame (boot p a b) p n) 1) (lane (frame (boot p a b) p n) 2) := by
  have h := reads p a b n
  have g := reads p a b (n+1)
  rw [g.1,g.2,h.1,h.2,output]
  exact ⟨rfl,rfl⟩

theorem held (i : Nat) (l : i≤(p n).delay) :
    Has (station (frame (boot p a b) p n) (12+2*i))
      (stored (value p a b (n+1)) (value p a b (n+2))) := by
  rw [output]
  exact (recurrence p a b n).wait l

end Rule30.MovingReel.March.Duo
