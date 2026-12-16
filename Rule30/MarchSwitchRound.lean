import Rule30.MarchSwitchRead

/-! Every gate result passes through storage and then selects a
command. Both output lanes pass directly to the next gate. -/
namespace Rule30.MovingReel.March.Switch
open Cache (keep)
open Fifo (Gate lane)
open Echo (route Has Agree through)
open ForwardLoom.Braid (view view_run)

open Duo (Instruction gate put waits save active wait stored live)

def time (u : Instruction) := 486+52*u.delay
def distance (u : Instruction) := 214+26*u.delay
def install (u : Instruction) (p : Row) :=
  route (gate u.op) (route Duo.put (route (waits u.delay) (load p)))

def next (z : Row) (u : Instruction) := view (run z (time u)) (-(distance u:Int))

variable {p z x y : Row} {a b : Bool} {i : Nat} {u : Instruction}

theorem contracts (h : Agree x y i) (u : Instruction) :
    Agree (install u x) (install u y) (i+1) := by
  have r := through h (orders false)
  have b := narrow (n:=i+76) (p:=head x false) (q:=head y false) r
  have e := through (through (through b (waits u.delay)) Duo.put) (gate u.op)
  intro j l g
  exact e _ (by omega) g

theorem staged (w : Echo.West z (install u p)) (h : Has z (live a b)) :
    lane z 1=a ∧ lane z 2=b ∧
    Echo.West (station z 12) (route (waits u.delay) (load p)) ∧
    Has (station z 12) (stored b (u.op a b)) := by
  have g := active (f:=u.op)
    (p:=route Duo.put (route (waits u.delay) (load p))) w h
  have v := save b (u.op a b) g.2.2.1 g.2.2.2
  rw [Echo.compose,show 5+Duo.put.length=12 by decide] at v
  exact ⟨g.1,g.2.1,v⟩

theorem waiting (w : Echo.West z (install u p)) (h : Has z (live a b))
    (l : i≤u.delay) : Has (station z (12+2*i)) (stored b (u.op a b)) := by
  have e : waits u.delay=waits i++waits (u.delay-i) := by
    unfold waits
    rw [List.replicate_append_replicate,show 2*i+2*(u.delay-i)=2*u.delay by omega]
  have g := (staged w h).2.2
  rw [e,route,List.foldr_append] at g
  have v := wait b (u.op a b) i (p:=route (waits (u.delay-i)) (load p)) g.1 g.2
  rw [Echo.compose,List.length_replicate] at v
  exact v.2

theorem round (w : Echo.West z (install u p)) (h : Has z (live a b)) :
    Echo.West (next z u) p ∧ Has (next z u) (live (b && u.op a b) (!b && u.op a b)) := by
  have g := (staged w h).2.2
  have a0 := wait b (u.op a b) u.delay g.1 g.2
  rw [Echo.compose,List.length_replicate] at a0
  have v := returns a0.1 a0.2
  unfold sense at v
  rw [show station (view (run (station z (12+2*u.delay)) 18) 20) 6=next z u by
    funext j
    rw [station,station,view_run,view_run,view_run,next,view,view,view,view,←run_add,←run_add]
    rw [show 26*(12+2*u.delay)+(18+26*6)=time u by unfold time;omega,
      show position (12+2*u.delay)+(20+(position 6+j))= -(distance u:Int)+j by
        unfold distance position;omega]] at v
  exact v

end Rule30.MovingReel.March.Switch
