import Rule30.TwoFeedbackCrossGuard

/-!
Five eight-cell packets. Three shielded 13-tick turns implement a
five-cycle or a transposition. Both words consume exactly the same
space, move the register 18 cells left and restore the unread tape.
-/
namespace Rule30.Two.Feedback.Five
open Recurrent Control Packet Plan.Packed Stride Routing Routing.Op

abbrev State := Fin 5

def act (b : Bool) (s : State) : State := if b then [0,1,4,3,2][s.val]! else s+3

def eval : List Bool → State → State
  | [],s => s
  | b::w,s => eval w (act b s)

theorem compose (u v : List Bool) (s : State) : eval (u++v) s=eval v (eval u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,eval,ih,eval]

def packet (s : State) := [78,238,26,50,178][s.val]!
def code (b : Bool) := if b then 402597 else 140453
def commands (b : Bool) := [code b,code false,code false]

def slot (b : Bool) (y : Row) := Dense.load (commands b) y
def load : List Bool → Row → Row
  | [],y => y
  | b::w,y => slot b (load w y)

structure Held (r y : Row) (s : State) : Prop where
  base : LeftEq r y
  data : Has r 0 8 (packet s)

def Live (r : Row) (w : List Bool) (y : Row) (s : State) := Held r (load w y) s

theorem safe (b : Bool) : (commands b).all Dense.safe=true := by decide +revert +kernel

private def plans (b : Bool) (s : State) : Dense.Steps := [
  [(10,"33313"),(12,"13333"),(12,"33133")],
  [(9,"13333"),(8,"13333"),(8,"13333")],
  [(8,"13333"),(8,"13333"),(10,"31333")],
  [(8,"13333"),(10,"31333"),(10,"33313")],
  [(10,"31333"),(10,"33313"),(12,"13333")],
  [(11,"33331"),(11,"33331"),(11,"33313")],
  [(8,"13333"),(10,"31333"),(10,"33313")],
  [(8,"13333"),(8,"13333"),(8,"13333")],
  [(6,"13333"),(9,"31333"),(8,"13333")],
  [(12,"31333"),(15,"13333"),(15,"31333")]][5*b.toNat+s.val]!

private def check (s : State) : List Nat → Dense.Steps → Nat → Nat → Bool
  | [],[],n,a => decide (8≤n) && agree 8 a (packet s)
  | q::qs,(m,p)::ps,n,a =>
    let z := join 1 19 q a
    let u := evolve z 13
    let d := Stride.parse p
    (elapsed d == 13) && checkSteps u m (19+n) z d && check s qs ps m u
  | _,_,_,_ => false

private theorem checked (b : Bool) (s : State) :
    check (act b s) (commands b) (plans b s) 8 (packet s)=true := by decide +revert +kernel

private theorem run_all {s : State} {qs : List Nat} {ps : Dense.Steps}
    {x y : Row} {n a : Nat} (u : qs.all Dense.safe=true)
    (h : LeftEq x (Dense.load qs y)) (v : Has x 0 n a)
    (ok : check s qs ps n a=true) : Held (frame x qs.length) y s := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,frame_zero]
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨h,v.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨f,g⟩ := readied (Dense.shielded u.1) h
      have z : Has x (-19) 19 q := f
      have t := sound (z.append v) ok.1.2
      rw [ok.1.1] at t
      have e : LeftEq (frame x 1) (Dense.load qs y) := by
        intro i hi
        have l := g i hi
        change run x 13 (i+13-19)=_ at l
        rw [show i+13-19=i-6 by omega] at l
        exact l
      have j : Has (frame x 1) 0 m (evolve (join 1 19 q a) 13) := by
        intro i hi
        rw [t _ hi,frame]
        congr 1
        omega
      rw [List.length_cons,Nat.add_comm,frame_add]
      exact ih u.2 e j ok.2

variable {r y : Row} {b : Bool} {s : State} {u v : List Bool}

theorem Held.next (a : Held r (slot b y) s) : Held (frame r 3) y (act b s) :=
  run_all (qs:=commands b) (ps:=plans b s) (s:=act b s) (y:=y) (safe b) a.base a.data (checked b s)

theorem Live.next (a : Live r (b::v) y s) : Live (frame r 3) v y (act b s) :=
  Held.next (b:=b) (y:=load v y) a

theorem Live.execute (a : Live r (u++v) y s) :
    Live (frame r (3*u.length)) v y (eval u s) := by
  induction u generalizing r s with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact a
  | cons b u ih =>
    rw [List.cons_append] at a
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,eval]
    exact ih a.next

theorem Live.finish (a : Live r u y s) : Held (frame r (3*u.length)) y (eval u s) :=
  Live.execute (v:=[]) (u:=u) (y:=y) (by simpa using a)

end Rule30.Two.Feedback.Five
