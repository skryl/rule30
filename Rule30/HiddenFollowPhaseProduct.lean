import Rule30.HiddenFollowPhaseTravel

/-!
The order of two instructions encodes each bit separately.
A pair of adjacent ones saves one 34-tick delay. Two zero
instructions restore the low state before the next pair.
Thus the elapsed time accumulates an unbounded dot product.
-/
namespace Rule30.HiddenFollow.Phase
open Ruler (frame)
open State (low)

def record (a b : Bool) := [!a, a, b, !b, false, false]

def compile : List (Bool × Bool) → List Bool
  | [] => []
  | (a,b)::v => record a b++compile v

def dot : List (Bool × Bool) → Nat
  | [] => 0
  | (a,b)::v => (a && b).toNat+dot v

def Installed (x : Row) (j : Int) (u : List (Bool × Bool)) :=
  low.On x j ∧ Cold x j 18 (compile u)

theorem one : ∀ a b,
    distance (record a b)=5736 ∧ finish low (record a b)=low ∧
    elapsed low (record a b)+34*(a && b).toNat=4342 := by
  decide +kernel

theorem total (u : List (Bool × Bool)) :
    distance (compile u)=5736*u.length ∧ (compile u).length=6*u.length ∧
    finish low (compile u)=low ∧ elapsed low (compile u)+34*dot u=4342*u.length := by
  induction u with
  | nil => decide +kernel
  | cons z u ih =>
    obtain ⟨a,b⟩ := z
    obtain ⟨x,y,t⟩ := one a b
    have c : (record a b).length=6 := rfl
    rw [compile,dot,distance_append,finish_append,elapsed_append,List.length_append,
      List.length_cons,x,y,c,ih.1,ih.2.1,ih.2.2.1]
    exact ⟨by omega,by omega,rfl,by omega⟩

variable {x : Row} {j : Int} {u : List (Bool × Bool)}

theorem Installed.product (h : Installed x j u) :
    ∃ t : Nat, t+34*dot u=4342*u.length ∧
      (∀ r<t, Border (frame x r) (j-5736*↑u.length) (18+78*u.length+r)) ∧
      State.low.On (frame x t) (j-5736*↑u.length) := by
  obtain ⟨w,l,f,t⟩ := total u
  have e := travel (bs:=compile u) (tail:=[]) h.1 (by rw [List.append_nil];exact h.2)
  rw [w,l,f,show low.phase=18 by rfl,show (↑(5736*u.length:Nat):Int)=5736*↑u.length by omega,
    show 13*(6*u.length)=78*u.length by omega] at e
  exact ⟨_,t,e.2.2,e.1⟩

theorem Installed.breaks (h : Installed x j u) :
    ∃ t : Nat, t+34*dot u=4342*u.length ∧
      (∀ r<t, Border (frame x r) (j-5736*↑u.length) (18+78*u.length+r)) ∧
      ¬Border (frame x t) (j-5736*↑u.length) (18+78*u.length+t) := by
  obtain ⟨t,e,g,f⟩ := h.product
  refine ⟨t,e,g,fun z => f.breaks (z.rephase ?_)⟩
  rw [show low.phase=18 by rfl]
  omega

end Rule30.HiddenFollow.Phase
