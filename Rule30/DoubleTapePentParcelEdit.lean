import Rule30.DoubleTapePentParcelLocal

/-!
Every raw literal can be changed after the pass begins. Changing
one site switches that query, updates the actual stationary report,
and restores the entire unread tape at the original pass boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
open Two.Feedback
open Five (Device)
open Five.Guarded (after after_after)
open Recurrent (frame frame_add frame_zero toggle)
open Flash (drift elapsed Seen)
set_option Elab.async false

def view (x : Row) (i : Nat) : Row := fun j => x (j-(248+18*i))
def flip (x : Row) (i : Nat) := toggle (run x (tick i)) (site i)

theorem coordinate_view (x : Row) (i : Nat) :
    frame (port x 41) (3*i)=view (run x (tick i)) i := by
  funext j
  rw [atPort,frame,view]
  unfold exposed
  rw [Recurrent.translate,←run_add]
  unfold tick
  congr 1 <;> omega

theorem toggle_view (x : Row) (i : Nat) :
    toggle (frame (port x 41) (3*i)) (-1)=view (flip x i) i := by
  rw [coordinate_view]
  funext j
  simp only [flip,toggle,view,show (j-(248+18*i)=site i)=(j= -1) by
    apply propext;unfold site;omega]

variable {u w : List Bool} {x y : Row} {d : Device} {s : State} {i k : Nat} {b : Bool}

theorem suffix (a : (body (u++w) d).Live x y s) :
    (body w d).Live (frame x (3*u.length)) y (Five.eval u s) := by
  induction u generalizing s x with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact a
  | cons c u ih =>
    rw [List.cons_append,body] at a
    rw [List.length_cons,show 3*(u.length+1)=3+3*u.length by omega,frame_add,Five.eval]
    exact ih a.split.2

private theorem actual (a : Five.Held (frame (view x i) (k-3*i))
    (supply (drift k) y) (encode s)) (l : 3*i≤k) :
    Seen k (run x (elapsed k-tick i)) s ∧
    Down (run x (Flash.period k-tick i)) y ∧ Mode (run x (Flash.period k-tick i)) s := by
  have e := opening a
  have g := Pent.send a
  dsimp only at g
  rw [Three.Cards.recurrent_after,after_after] at e g
  have r : Five.Guarded.after (view x i) (13*(k-3*i)+455) (19*(k-3*i)+611)=
      Five.Guarded.after x (elapsed k-tick i) (elapsed k-tick i+drift k) := by
    funext j
    unfold view
    rw [Five.Guarded.after,Five.Guarded.after,shift,shift,Ruler.frame,Ruler.frame,Recurrent.translate]
    unfold elapsed drift tick
    congr 1 <;> omega
  have v : Five.Guarded.after (view x i) (13*(k-3*i)+(455+Quad.time (drift k)))
      (19*(k-3*i)+(611+Quad.cells (drift k)))=run x (Flash.period k-tick i) := by
    funext j
    unfold view
    rw [Five.Guarded.after,shift,Ruler.frame,Recurrent.translate]
    unfold Flash.period drift tick Quad.time Quad.cells
    congr 1 <;> omega
  rw [r] at e
  rw [v] at g
  exact ⟨Flash.seen e,g⟩

def edited (u w : List Bool) (b : Bool) (s : State) :=
  label (Five.eval (u++(!b)::w) (label s))

theorem switch (a : Down x ((block (u++b::w)).make y)) (h : Mode x s)
    (l : (u++b::w).length≤12) :
    let k := width (u++b::w).length
    let z := flip x u.length
    Seen k (run z (elapsed k-tick u.length)) (edited u w b s) ∧
    Down (run z (Flash.period k-tick u.length)) y ∧ Mode (run z (Flash.period k-tick u.length)) (edited u w b s) := by
  let n := (u++b::w).length
  let tail := finish n
  let k := width n
  have r := Loop.released (p:=block (u++b::w)) a h
  have eq : (block (u++b::w)).drift=drift k := by rw [Loop.drift,cost l];rfl
  rw [eq] at r
  have p := suffix (u:=u) (w:=b::w) (d:=tail) r
  rw [body] at p
  have g := p.front.2
  rw [toggle_view] at g
  have f := (body ((!b)::w) tail).run g
  change Five.Held (frame _ (body _ tail).cost) _ ((body _ tail).action _) at f
  have z : 3*n+tail.cost=k := (rotations ⟨n,by unfold n;omega⟩ 0).1
  have le : 3*u.length≤k := by simp only [n,List.length_append,List.length_cons] at z;omega
  have steps : (body ((!b)::w) tail).cost=k-3*u.length := by
    rw [length,List.length_cons]
    simp only [n,List.length_append,List.length_cons] at z
    omega
  have act : (body ((!b)::w) tail).action (Five.eval u (label s))=encode (edited u w b s) := by
    rw [execute,edited,Five.compose]
    have rot : decode (tail.action (Five.eval ((!b)::w) (Five.eval u (label s))))=
        label (Five.eval ((!b)::w) (Five.eval u (label s))) :=
      (rotations ⟨n,by unfold n;omega⟩ _).2
    rw [←rot,encode_decode]
  rw [steps,act] at f
  exact actual f le

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
