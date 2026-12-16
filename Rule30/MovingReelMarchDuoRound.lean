import Rule30.MovingReelMarchDuoGate

/-!
One gate, one write, any requested number of waits and one common
read. Both the old tail and the generated output survive the entire
interval. The following western field is unrestricted.
-/
namespace Rule30.MovingReel.March.Duo
open Cache (keep)
open Fifo (Gate lane)
open Echo (route Has Agree through)
open ForwardLoom.Braid (view view_run)

structure Instruction where
  op : Gate
  delay : Nat

def time (u : Instruction) := 408+52*u.delay
def distance (u : Instruction) := 185+26*u.delay
def waits (n : Nat) := List.replicate (2*n) keep
def install (u : Instruction) (p : Row) :=
  route (gate u.op) (route put (route (waits u.delay) (scan (route take p))))

def next (z : Row) (u : Instruction) := view (run z (time u)) (-(distance u:Int))

variable {p z x y : Row} {a b : Bool} {i : Nat} {u : Instruction}

theorem contracts (h : Agree x y i) (u : Instruction) :
    Agree (install u x) (install u y) (i+1) := by
  have e := through (through (through (close (through h take)) (waits u.delay)) put) (gate u.op)
  intro j l g
  exact e _ (by omega) g

theorem staged (w : Echo.West z (install u p)) (h : Has z (live a b)) :
    lane z 1=a ∧ lane z 2=b ∧
    Echo.West (station z 12) (route (waits u.delay) (scan (route take p))) ∧
    Has (station z 12) (stored b (u.op a b)) := by
  have g := active (f:=u.op)
    (p:=route put (route (waits u.delay) (scan (route take p)))) w h
  have v := save b (u.op a b) g.2.2.1 g.2.2.2
  rw [Echo.compose,show 5+put.length=12 by decide] at v
  exact ⟨g.1,g.2.1,v⟩

theorem waiting (w : Echo.West z (install u p)) (h : Has z (live a b))
    (l : i≤u.delay) : Has (station z (12+2*i)) (stored b (u.op a b)) := by
  have e : waits u.delay=waits i++waits (u.delay-i) := by
    unfold waits
    rw [List.replicate_append_replicate,show 2*i+2*(u.delay-i)=2*u.delay by omega]
  have g := (staged w h).2.2
  rw [e,route,List.foldr_append] at g
  have v := wait b (u.op a b) i (p:=route (waits (u.delay-i)) (scan (route take p))) g.1 g.2
  rw [Echo.compose,List.length_replicate] at v
  exact v.2

theorem round (w : Echo.West z (install u p)) (h : Has z (live a b)) :
    Echo.West (next z u) p ∧ Has (next z u) (live b (u.op a b)) := by
  have g := (staged w h).2.2
  have a0 := wait b (u.op a b) u.delay g.1 g.2
  rw [Echo.compose,List.length_replicate] at a0
  have c := capture a0.1 a0.2
  have v := returnPair b (u.op a b) c.1 c.2
  rw [show station (view (run (station z (12+2*u.delay)) 18) 10) take.length=next z u by
    funext j
    rw [station,station,view_run,view_run,view_run,next,view,view,view,view,←run_add,←run_add,
      show take.length=3 by decide]
    rw [show 26*(12+2*u.delay)+(18+26*3)=time u by unfold time;omega,
      show position (12+2*u.delay)+(10+(position 3+j))= -(distance u:Int)+j by
        unfold distance position;omega]] at v
  exact v

end Rule30.MovingReel.March.Duo
