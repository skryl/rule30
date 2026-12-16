import Rule30.CopperGuardScale

/-!
Deleting any prefix without appending can never give count 155.
This includes all possible words, before imposing a packet code.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (launch body limit)

theorem half (w : Word) : 2^(3*w.length)≤2*launch 0 w := by
  rw [Queue.formula,Nat.pow_zero,Nat.one_mul]
  suffices h : 2^(3*w.length)≤2*body w+1 by omega
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 by decide,body]
    omega

theorem deleteEq (u v : Word) :
    launch 0 (u++v)+2^(3*u.length)=launch (3*u.length) v+launch 0 u := by
  rw [Queue.added,Queue.formula (3*u.length),Nat.mul_succ,limit,Nat.zero_add];omega

theorem deleteTwo (u : Word) (c d : Bool) (v : Word) :
    ¬Seen (launch 0 ((u++[c,d])++v)) (launch (3*(u++[c,d]).length) v) := by
  generalize h : launch 0 ((u++[c,d])++v)=a
  generalize i : launch (3*(u++[c,d]).length) v=b
  have e := deleteEq (u++[c,d]) v
  rw [h,i,Queue.added,limit,Nat.zero_add,List.length_append,
    show [c,d].length=2 from rfl,Nat.mul_add,Nat.pow_add,
    show 2^(3*2)=64 by decide] at e
  have x := half u
  have y := (Queue.range 0 u).2
  rw [limit,Nat.zero_add] at y
  cases c <;> cases d
  · rw [show body [false,false]=36 by decide] at e
    exact gap (k:=3*u.length) 3 (by omega) (by omega)
  · rw [show body [false,true]=52 by decide] at e
    exact gap (k:=3*u.length) 4 (by omega) (by omega)
  · rw [show body [true,false]=38 by decide] at e
    exact gap (k:=3*u.length) 3 (by omega) (by omega)
  · rw [show body [true,true]=54 by decide] at e
    exact gap (k:=3*u.length) 5 (by omega) (by omega)

theorem delete (u v : Word) :
    ¬Seen (launch 0 (u++v)) (launch (3*u.length) v) := by
  rw [←List.reverse_reverse u]
  rcases u.reverse with _|⟨d,_|⟨c,u⟩⟩
  · rintro ⟨r,h⟩
    simp [count] at h
  · rintro ⟨r,h⟩
    have a := (narrow _ h).1
    have e : launch 0 ([d]++v)+8=launch 3 v+launch 0 [d] := deleteEq [d] v
    change launch 0 ([d]++v)+_<launch 3 v at a
    have := Nat.two_pow_pos r
    omega
  rw [List.reverse_cons,List.reverse_cons,List.append_assoc u.reverse [c] [d]]
  exact deleteTwo u.reverse c d v

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
