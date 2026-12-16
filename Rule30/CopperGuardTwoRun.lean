import Rule30.CopperGuardTwo
import Rule30.CompassSirenVisit

/-!
Once a generated 11 exists, pairs 11 and 00 undergo respectively
11 → 1100 and 00 → empty at aligned boundaries. A true pair
therefore survives at every such boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open CTS (initial next halted)
open Siren (after add)

theorem twiceAdd (u v : Word) : twice (u++v)=twice u++twice v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,twice,twice,ih,List.cons_append,List.cons_append]

theorem continues (u : Word) (h : true∈u) (n : Nat) :
    ∃ v, true∈v ∧ after (CTS.initial prog (twice u)) (2*n)=CTS.initial prog (twice v) := by
  induction n generalizing u with
  | zero => exact ⟨u,h,rfl⟩
  | succ n ih =>
    cases u with
    | nil => contradiction
    | cons b u =>
      rw [twice,show 2*(n+1)=2+2*n by omega,add,pair]
      cases b
      · simp only [Bool.false_eq_true,if_false,List.append_nil]
        exact ih u (by simpa using h)
      rw [if_pos rfl,if_pos rfl,List.append_assoc,
        show [true,true]++[false,false]=twice [true,false] from rfl,←twiceAdd]
      exact ih _ (by simp)

theorem persists (w : Word) (h : true∈w) (n : Nat) :
    (after (CTS.initial prog (data w)) n).tape≠[] := by
  have g : true∈(List.replicate (w.count true) true++[false]) := by
    have k := List.count_pos_iff.mpr h
    simp [show w.count true≠0 by omega]
  obtain ⟨v,e,u⟩ := continues _ g n
  intro z
  have a := Siren.freeze z (count w.length+n)
  rw [←add,show n+(count w.length+n)=count w.length+2*n by omega,
    add,generated,output,u] at a
  rw [←a] at z
  cases v <;> contradiction

theorem stops (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial prog (data w)) ↔ true∉w := by
  constructor
  · rintro ⟨n,z⟩ h
    exact persists w h n z
  intro g
  refine ⟨count w.length+2,?_⟩
  change (after (CTS.initial prog (data w)) _).tape=[]
  rw [add,generated,output,List.count_eq_zero_of_not_mem g,
    show twice (List.replicate 0 true++[false])=[false,false] from rfl,pair]
  rfl

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
