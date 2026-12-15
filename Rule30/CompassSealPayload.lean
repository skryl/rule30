import Rule30.CompassSealLegal

/-!
At each command use Bell's free terminal payload for the
consumed prefix followed by the fixed program. The seed and both
tails are unchanged. The new indices increase strictly.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)
open Bell (emit)

def payload (p : Target) (u : Word) := Bell.number (u++Bell.format p)

def serial (p : Target) (u v : Word) :=
  Bell.launch p (payload p u) u.length v

def initial (p : Target) (w : Word) := Bell.launch p (Bell.program p) 0 w

def date (p : Target) (w u v : Word) := 32*(serial p u v-initial p w)+1

variable {p : Target} {u v w : Word} {b : Bool}

theorem start (p : Target) (w : Word) : serial p [] w=initial p w := rfl

theorem grows (p : Target) (u : Word) (b : Bool) :
    payload p u<payload p (u++[b]) := by
  induction u with
  | nil => simp [payload,Bell.number];omega
  | cons a u ih =>
    unfold payload at *
    rw [List.cons_append,List.cons_append,List.cons_append,Bell.number,Bell.number]
    omega

theorem larger (p : Target) (z z' : Nat) (e : z<z') (j : Nat) (v : Word) :
    Bell.body p z j v<Bell.body p z' j v := by
  induction v generalizing j with
  | nil => simp [Bell.body,Bell.terminal];omega
  | cons b v ih =>
    have := ih (j+1)
    rw [Bell.body,Bell.body];omega

theorem later (p : Target) (u : Word) (b : Bool) (v : Word) :
    serial p u (b::v)<serial p (u++[b]) (v++emit p u.length b) := by
  have a := Bell.complete p (payload p u) u.length b v
  have g := Bell.progress p (payload p u) u.length b v
  have y := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right g) a
  apply Nat.lt_trans y
  rw [serial,List.length_append,List.length_singleton,Bell.launch,Bell.launch]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right
    (larger _ _ _ (grows p u b) _ _) 1) (Bell.positive _)

theorem increasing (y : Word) (h : check p y.length w u v=true) :
    serial p y w≤serial p (y++u) v := by
  induction u generalizing y w with
  | nil =>
    rw [empty] at h
    rw [h,List.append_nil]
    exact Nat.le_refl _
  | cons b u ih =>
    obtain ⟨z,rfl,g⟩ := peel.mp h
    have r : check p (y++[b]).length (z++emit p y.length b) u v=true := by
      simpa using g
    have f := ih (y++[b]) r
    rw [List.append_assoc,List.singleton_append] at f
    exact Nat.le_trans (Nat.le_of_lt (later ..)) f

theorem reachable (h : check p 0 w u v=true) : initial p w≤serial p u v :=
  increasing (p:=p) (w:=w) (u:=u) (v:=v) [] h

theorem forward (h : check p 0 w u (b::v)=true) :
    date p w u (b::v)<date p w (u++[b]) (v++emit p u.length b) := by
  have r := reachable h
  have s := later p u b v
  unfold date
  omega

theorem opening (p : Target) (w : Word) : date p w [] w=1 := by
  rw [date,start,Nat.sub_self]

end Rule30.Rotor.Front.Pair.Compass.Seal
