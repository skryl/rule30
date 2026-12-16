import Rule30.CopperGuardScreenPrepare

/-!
An effective width-only search. The tested interval may depend
on the size r of the lower field but is fixed before the
prefix and suffix padding h are chosen.
-/
namespace Rule30.Copper.GuardScreen
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open GuardBobbin (Q cycle)

structure Spec where
  m : Nat
  lo : Nat
  bound : Nat → Nat
  rank : Nat → Nat → Nat
  clock : Nat → Clock
  space : ∀ r h, 25*h+r+2≤rank r h+1

structure Plan where
  r : Nat
  h : Nat
  a : Nat
  p : Nat
  t : Nat

def key (s : Spec) (v : Plan) := s.rank v.r v.h

def good (s : Spec) (v : Plan) :=
  s.lo≤v.r ∧ v.a<v.h ∧ v.p%4=1 ∧ v.p<cycle (key s v) ∧ v.t<cycle (key s v) ∧
    Ready (s.clock (key s v)) (key s v) v.r s.m (s.bound v.r) v.a v.p v.t

def test (s : Spec) (v : Plan) :=
  let k := key s v
  decide (s.lo≤v.r ∧ v.a<v.h ∧ v.p%4=1 ∧ v.p<cycle k ∧ v.t<cycle k) &&
    (List.range (s.bound v.r+1)).all fun i =>
      decide (i%modulus v.r≤s.m →
        (GuardBobbin.raw (s.clock k) k (v.p*(v.t+Q^v.a*i))=true ↔ i%modulus v.r=0))

theorem tested (s : Spec) (v : Plan) : test s v=true ↔ good s v := by
  simp only [test,good,Ready,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range,Nat.lt_succ_iff,and_assoc]

def list (s : Spec) (n : Nat) : List Plan :=
  (List.range (n+1)).flatMap fun r =>
    let h := n-r
    let k := s.rank r h
    (List.range h).flatMap fun a =>
      (List.range (cycle k)).flatMap fun p =>
        (List.range (cycle k)).map fun t => ⟨r,h,a,p,t⟩

def attempt (s : Spec) (n : Nat) := (list s n).find? (test s)

theorem present (s : Spec) (v : Plan) (l : good s v) : v∈list s (v.r+v.h) := by
  refine List.mem_flatMap.mpr ⟨v.r,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_cancel_left]
  exact List.mem_flatMap.mpr ⟨v.a,List.mem_range.mpr l.2.1,
    List.mem_flatMap.mpr ⟨v.p,List.mem_range.mpr l.2.2.2.1,
      List.mem_map.mpr ⟨v.t,List.mem_range.mpr l.2.2.2.2.1,rfl⟩⟩⟩

theorem available (s : Spec) : ∃ n, (attempt s n).isSome=true := by
  obtain ⟨r,h,u,f⟩ := prepare s.m s.lo s.bound
  obtain ⟨a,p,t,g,o,b,x,y⟩ := f (s.clock (s.rank r h)) _ (s.space r h)
  let v : Plan := ⟨r,h,a,p,t⟩
  have e : good s v := ⟨u,g,o,b,x,y⟩
  refine ⟨v.r+v.h,?_⟩
  cases z : attempt s (v.r+v.h) with
  | some _ => rfl
  | none =>
    exact False.elim ((List.find?_eq_none.mp z v (present s v e)) ((tested s v).mpr e))

def search (s : Spec) :=
  Queue.Mask.search (fun n => (attempt s n).isSome) 0 (available s) (by omega)

def choose (s : Spec) := (attempt s (search s).val).get (search s).property

theorem chosen (s : Spec) : good s (choose s) := by
  have a : attempt s (search s).val=some (choose s) := (Option.some_get (search s).property).symm
  exact (tested s _).mp (List.find?_some a)

end Rule30.Copper.GuardScreen
