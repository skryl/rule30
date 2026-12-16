import Rule30.ForwardLoomCarouselVisit

/-! All four contacts display the same bit. The active one is chosen
by the two other live bits, without any change to the common code. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Recurrent (frame frame_add frame_zero)

def route : List Pair → Code
  | [] => []
  | p::ps => station p ++ route ps

def sweep := route [0,1,2,3]
def when (p : Pair) := 126*p.val+71
def force (x : Row) (p : Pair) (v : Bool) :=
  frame (set (frame x (when p)) v) (504-when p)

variable {x y : Row} {a b c : Bool} {p : Pair} {ps : List Pair}

theorem passes (g : Packet x (load (route ps) y) (bits a b c)) :
    Packet (frame x (126*ps.length)) y (bits a b c) := by
  induction ps generalizing x with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact g
  | cons p ps ih =>
    rw [route,load.add] at g
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add]
    exact ih (passthrough g)

theorem divide (p : Pair) : ∃l r : List Pair,
    l.length=p.val ∧ l.length+1+r.length=4 ∧ sweep=route l ++ (station p ++ route r) := by
  let w : List Pair := [0,1,2,3]
  refine ⟨w.take p.val,w.drop (p.val+1),?_⟩
  have t : ∀q : Pair,(w.take q.val).length=q.val ∧
      (w.take q.val).length+1+(w.drop (q.val+1)).length=4 ∧
      w=w.take q.val++q::w.drop (q.val+1) := by decide +kernel
  obtain ⟨a,b,c⟩ := t p
  have m (l r : List Pair) : route (l++r)=route l++route r := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [List.cons_append,route,ih,route,List.append_assoc]
  refine ⟨a,b,?_⟩
  change route w=_
  conv => lhs;rw [c,m,route]

theorem observed (g : Packet x (load sweep y) (bits a b c)) (p : Pair) :
    frame x (when p) 7=a := by
  obtain ⟨l,r,u,_,e⟩ := divide p
  rw [e,load.add,load.add] at g
  rw [when,←u,frame_add]
  exact (landed (passes g)).read

theorem chosen (g : Packet x (load sweep y) (bits a b c)) (v : Bool) :
    Packet (force x (slot b c) v) y (bits v b c) := by
  obtain ⟨l,r,u,t,e⟩ := divide (slot b c)
  rw [e,load.add,load.add] at g
  rw [force,when,←u,frame_add,show 504-(126*l.length+71)=55+126*r.length by omega,frame_add]
  exact passes (ps:=r) (overwrite (passes (ps:=l) g) v)

theorem swept (g : Packet x (load sweep y) (bits a b c)) :
    Packet (frame x 504) y (bits a b c) := passes (ps:=[0,1,2,3]) g

end Rule30.ForwardLoom.Carousel
