import Rule30.CopperGuardRailAlias

/-!
An arbitrary property invariant under eventual merging is decidable
on entries of a computable finite-state stream, with finitely many
fixed labels as advice. No bound on the merge time is supplied.
-/
namespace Rule30.Copper.GuardRail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false

open GuardSuffix (cover reject matched)
variable {m : Nat}

def test (d : Filter m) (yes no : List (Entry m)) (x : Entry m) (t : Nat) :=
  if reject d yes x t then some true else if reject d no x t then some false else none

theorem solves {d : Filter m} {x : Entry m} {yes no : List (Entry m)} {a : Prop}
    (y : (∃t,reject d yes x t=true) ↔ a)
    (n : (∃t,reject d no x t=true) ↔ ¬a) :
    Solves (test d yes no x) a := by
  constructor
  · by_cases h : a
    · obtain ⟨t,e⟩ := y.mpr h
      exact ⟨t,true,by rw [test,if_pos e]⟩
    obtain ⟨t,e⟩ := n.mpr h
    exact ⟨t,false,by rw [test,if_neg (fun g => h (y.mp ⟨_,g⟩)),if_pos e]⟩
  intro t b e
  unfold test at e
  split at e
  · rename_i u
    have z := y.mp ⟨_,u⟩
    simp only [Option.some.injEq] at e
    simp [←e,z]
  split at e
  · rename_i u
    have z := n.mp ⟨_,u⟩
    simp only [Option.some.injEq] at e
    simp [←e,z]
  contradiction

def Invariant (d : Filter m) (a : Entry m → Prop) :=
  ∀x y,Meets d x y → (a x ↔ a y)

theorem advice (d : Filter m) (total : ∀x,¬Hit d x)
    (a : Entry m → Prop) (h : Invariant d a) :
    ∃yes no : List (Entry m),yes.length≤m ∧ no.length≤m ∧
      ∀x,Solves (test d yes no x) (a x) := by
  classical
  obtain ⟨xs,b,_,u⟩ := cover d
  let take (r : Entry m → Prop) := xs.filter fun z => decide (r z)
  have short (r : Entry m → Prop) : (take r).length≤m :=
    Nat.le_trans (List.length_filter_le _ _) b
  refine ⟨take a,take (fun z => ¬a z),short _,short _,?_⟩
  intro x
  obtain ⟨v,k,t⟩ := u x (total x)
  apply solves
  · rw [matched]
    simp only [take,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨z,⟨_,e⟩,g⟩
      exact (h _ _ g).mpr e
    exact fun e => ⟨v,⟨k,(h _ _ t).mp e⟩,t⟩
  rw [matched]
  simp only [take,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨z,⟨_,e⟩,g⟩
    exact fun y => e ((h _ _ g).mp y)
  exact fun e => ⟨v,⟨k,fun y => e ((h _ _ t).mpr y)⟩,t⟩

end Rule30.Copper.GuardRail
