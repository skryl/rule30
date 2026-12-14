import Rule30.CompassRingPop

/-!
A nonempty suffix is scanned until a pop produces the empty signal.
The index and bit of the last symbol are the two search outputs.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)
open HeadPilot (q live)

inductive Search : Row → Nat → Bool → Nat → Prop
  | stop {x j t} : Pop x j t → q.after x t 2=true → Search x j (x 142) t
  | more {x j t k b u} : Pop x j t → Search (q.after x t) k b u → Search x k b (t+u)

theorem nonempty {x : Row} {j t : Nat} {b : Bool} (h : Search x j b t) :
    x 2=false := by
  cases h with
  | stop a _ => exact a.1
  | more a _ => exact a.1

theorem determined {x : Row} {i j t u : Nat} {b c : Bool}
    (h : Search x i b t) (g : Search x j c u) :
    i=j ∧ b=c ∧ t=u := by
  induction h generalizing j c u with
  | stop p z =>
    cases g with
    | stop r _ =>
      obtain ⟨rfl,rfl⟩ := unique p r
      exact ⟨rfl,rfl,rfl⟩
    | more r s =>
      obtain ⟨_,rfl⟩ := unique p r
      rw [nonempty s] at z
      contradiction
  | more p a ih =>
    cases g with
    | stop r z =>
      obtain ⟨_,rfl⟩ := unique p r
      rw [nonempty a] at z
      contradiction
    | more r s =>
      obtain ⟨_,rfl⟩ := unique p r
      obtain ⟨rfl,rfl,rfl⟩ := ih s
      exact ⟨rfl,rfl,rfl⟩

theorem search (j : Nat) (u : Word) (b : Bool) :
    ∃ t, Search (row j (u++[b])) (j+u.length) b t ∧
      launch j (u++[b])+t=scale (j+u.length)*208 := by
  induction u generalizing j with
  | nil =>
    have g : q.after (row j [b]) (skip j b []) 2=true := by
      rw [afterPop,empty];rfl
    have h := Search.stop (pop j b []) g
    rw [(data ..).1,List.head?_cons,show decide (some b=some true)=b by cases b <;> rfl] at h
    refine ⟨_,h,?_⟩
    rw [List.nil_append,(skipped ..).2.2,tip,stepScale,Nat.mul_assoc]
    rfl
  | cons a u ih =>
    obtain ⟨t,v,e⟩ := ih (j+1)
    rw [List.cons_append,List.length_cons,show j+(u.length+1)=j+1+u.length by omega]
    refine ⟨skip j a (u++[b])+t,.more (pop ..) ?_,?_⟩
    · rwa [afterPop]
    rw [←Nat.add_assoc,(skipped ..).2.2,e]

theorem reaches {j k t : Nat} {u : Word} {b c : Bool}
    (h : Search (row j (u++[b])) k c t) :
    k=j+u.length ∧ c=b ∧ launch j (u++[b])+t=scale k*208 := by
  obtain ⟨_,a,g⟩ := search j u b
  obtain ⟨rfl,rfl,rfl⟩ := determined h a
  exact ⟨rfl,rfl,g⟩

end Rule30.Rotor.Front.Pair.Compass.Ring
