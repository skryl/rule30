import Rule30.MovingReelMarchTripleCycle

/-!
A common rightward read transfers two generated operands into
the existing two-place queue. It accepts an arbitrary following
western field, including the field for any Duo program.
-/
namespace Rule30.MovingReel.March.Triple
open Echo (Has route)
open Fifo (lane)
open ForwardLoom.Braid (view view_run)

def line (m : Nat) (p : Row) := route (passes (5+2*m)) (Duo.scan (route Duo.take p))
def boot (m : Nat) (p : Row) (a b c : Bool) := setup (line m p) a b c
def duration (m : Nat) := 226+52*m
def distance (m : Nat) := 94+26*m
def exit (z : Row) (m : Nat) := view (run z (duration m)) (-(distance m:Int))

variable {p z : Row} {a b c : Bool} {m i : Nat}

theorem waiting (w : Echo.West z (line m p)) (h : Has z (source a b c)) (l : i≤m) :
    Echo.West (station z (5+2*i))
      (route (passes (2*(m-i))) (Duo.scan (route Duo.take p))) ∧
    Has (station z (5+2*i)) (record a b c) := by
  have q : passes (5+2*m)=passes 5++(passes (2*i)++passes (2*(m-i))) := by
    unfold passes
    rw [List.replicate_append_replicate,List.replicate_append_replicate,
      show 2*i+2*(m-i)=2*m by omega]
  rw [line,q,route,List.foldr_append,List.foldr_append] at w
  have e := loaded (p:=route (passes (2*i))
    (route (passes (2*(m-i))) (Duo.scan (route Duo.take p)))) w h
  have v := hold a b c i e.1 e.2
  rw [Echo.compose,passes,List.length_replicate] at v
  exact v

theorem release (w : Echo.West z (line m p)) (h : Has z (source a b c)) :
    Echo.West (exit z m) p ∧ Has (exit z m) (Duo.live (toggle a b c) a) := by
  have g := waiting w h (Nat.le_refl m)
  rw [Nat.sub_self,Nat.mul_zero] at g
  have r := Duo.capture (p:=route Duo.take p) g.1 (low g.2)
  have v := Duo.returnPair (toggle a b c) a r.1 r.2
  rw [show station (view (run (station z (5+2*m)) 18) 10) Duo.take.length=exit z m by
    funext j
    rw [station,station,view_run,view_run,view_run,exit,view,view,view,view,←run_add,←run_add,
      show Duo.take.length=3 by decide,
      show 26*(5+2*m)+(18+26*3)=duration m by unfold duration;omega,
      show position (5+2*m)+(10+(position 3+j))= -(distance m:Int)+j by
        unfold distance position;omega]] at v
  exact v

theorem direct (m : Nat) (p : Row) (a b c : Bool) :
    Echo.West (exit (boot m p a b c) m) p ∧
    Has (exit (boot m p a b c) m) (Duo.live (toggle a b c) a) :=
  release (fun _ l=>by rw [boot,setup,if_pos l]) (ready _ a b c)

theorem retained (m : Nat) (p : Row) (a b c : Bool) (l : i≤m) :
    sample (boot m p a b c) (2*i)=signal a b c :=
  observe (waiting (p:=p) (m:=m) (z:=boot m p a b c)
    (fun _ g=>by rw [boot,setup,if_pos g]) (ready _ a b c) l).2

def entry (m : Nat) (r : Duo.Plan) (a b c : Bool) :=
  exit (boot m (Duo.rail r) a b c) m

theorem program (m : Nat) (r : Duo.Plan) (a b c : Bool) :
    Duo.Ready r (entry m r a b c) (toggle a b c) a :=
  let e := direct m (Duo.rail r) a b c
  ⟨e.1,e.2⟩

theorem controlled (m : Nat) (r : Duo.Plan) (a b c : Bool) :
    lane (entry m r a b c) 1=(a ^^ (!b && !c)) ∧ lane (entry m r a b c) 2=a :=
  (program m r a b c).read

theorem nor (m : Nat) (r : Duo.Plan) (a b c : Bool) (e : (r 0).op=Bool.xor) :
    Duo.Ready (Duo.tail r) (Duo.next (entry m r a b c) (r 0)) a (!(b || c)) := by
  have h := (program m r a b c).forward
  rw [e,show (toggle a b c ^^ a)=(!(b || c)) by
    cases a <;> cases b <;> cases c <;> decide] at h
  exact h

end Rule30.MovingReel.March.Triple
