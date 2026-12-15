import Rule30.TwoFeedbackFive

/-!
Nine transformations, each in two turns. Four are permutations,
five have rank four. The input is exactly the ordinary eight-cell
packet. The right continuation and all unread commands are free.
-/
namespace Rule30.Two.Feedback.Five.Maps
open Control Recurrent Packet

abbrev Key := Fin 9
abbrev Program := List Key

def first (k : Key) : Nat :=
  [136046,140453,170973,495631,498265,434273,455382,225575,137319][k.val]!

def codes (k : Key) := [first k,140453]

def applyKey (k : Key) (s : State) : State := [
  [0,4,3,2,1],[2,3,4,0,1],[4,3,0,1,2],
  [3,4,0,1,2],[2,2,1,3,0],[4,0,4,1,2],
  [1,3,2,3,4],[1,2,2,4,3],[1,3,0,0,4]][k.val]![s.val]!

private def plans (k : Key) (s : State) : Dense.Steps := [
  [(9,"33331"),(10,"31333")],
  [(8,"1133311"),(8,"13333")],
  [(8,"13333"),(8,"13333")],
  [(8,"13333"),(9,"13333")],
  [(10,"33331"),(10,"13333")],
  [(10,"33313"),(12,"13333")],
  [(9,"13333"),(8,"13333")],
  [(8,"13333"),(8,"13333")],
  [(8,"13333"),(10,"31333")],
  [(10,"31333"),(10,"33313")],
  [(7,"13333"),(9,"31333")],
  [(8,"13333"),(8,"33133")],
  [(8,"13333"),(8,"33313")],
  [(9,"33331"),(10,"13333")],
  [(11,"31333"),(10,"13333")],
  [(8,"33133"),(8,"13333")],
  [(9,"13333"),(9,"31333")],
  [(10,"13333"),(10,"13333")],
  [(8,"13333"),(10,"33313")],
  [(12,"31333"),(10,"13333")],
  [(9,"33133"),(9,"13333")],
  [(9,"13333"),(10,"13333")],
  [(11,"13333"),(11,"31333")],
  [(8,"1313311"),(8,"13333")],
  [(12,"31333"),(11,"31333")],
  [(9,"33313"),(8,"13333")],
  [(10,"13333"),(10,"31333")],
  [(8,"13333"),(9,"13333")],
  [(8,"13333"),(10,"13333")],
  [(9,"31333"),(12,"13333")],
  [(10,"33313"),(10,"13333")],
  [(9,"13333"),(8,"31333")],
  [(9,"13333"),(9,"13333")],
  [(7,"13333"),(8,"13333")],
  [(12,"31333"),(14,"13333")],
  [(9,"13333"),(10,"13333")],
  [(8,"13333"),(9,"13333")],
  [(8,"13333"),(9,"13333")],
  [(8,"13333"),(9,"31333")],
  [(9,"31333"),(8,"31333")],
  [(10,"13333"),(10,"13333")],
  [(9,"13333"),(8,"31333")],
  [(8,"13333"),(8,"33313")],
  [(7,"13333"),(8,"33313")],
  [(10,"31333"),(12,"33313")]][5*k.val+s.val]!

set_option maxHeartbeats 3000000 in
theorem safe (k : Key) : (codes k).all Dense.safe=true := by decide +revert +kernel

set_option maxHeartbeats 5000000 in
private theorem checked (k : Key) (s : State) :
    Five.check (applyKey k s) (codes k) (plans k s) 8 (packet s)=true := by
  decide +revert +kernel

def eval : Program → State → State
  | [],s => s
  | k::u,s => eval u (applyKey k s)

def load : Program → Row → Row
  | [],y => y
  | k::u,y => Dense.load (codes k) (load u y)

def Live (x : Row) (u : Program) (y : Row) (s : State) := Held x (load u y) s

theorem compose (u v : Program) (s : State) : eval (u++v) s=eval v (eval u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih => rw [List.cons_append,eval,ih,eval]

variable {x y : Row} {u v : Program} {k : Key} {s : State}

theorem Live.next (h : Live x (k::u) y s) : Live (frame x 2) u y (applyKey k s) :=
  Five.run_all (qs:=codes k) (ps:=plans k s) (s:=applyKey k s)
    (y:=load u y) (safe k) h.base h.data (checked k s)

theorem Live.execute (h : Live x (u++v) y s) :
    Live (frame x (2*u.length)) v y (eval u s) := by
  induction u generalizing x s with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact h
  | cons k u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,eval]
    exact ih h.next

theorem Live.finish (h : Live x u y s) : Held (frame x (2*u.length)) y (eval u s) :=
  Live.execute (v:=[]) (u:=u) (y:=y) (by simpa using h)

end Rule30.Two.Feedback.Five.Maps
