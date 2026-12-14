import Rule30.CompassRingSearch

/-!
Each nonempty appendant compiles to three fixed counts of
clearances. Only the emptiness and last bit of the old suffix
select among them. A restore comparison is needed for a nonempty
old suffix.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)
open HeadPilot (q live)

structure Counts where
  fresh : Nat
  last : Bool → Nat

def table (v : Word) : Option Counts :=
  if v=[] then none else some ⟨body v-12,fun b => body (b::v)-208⟩

inductive Write : Row → Option Counts → Nat → Prop
  | idle {x} : Write x none 0
  | fresh {x c j t} : x 2=true → q.touch x (4*j) → q.Marks (4*j) c.fresh x t →
      Write x (some c) t
  | last {x c k b a e r} :
      Search x k b a →
      q.Marks (4*k) (c.last b) (q.after x a) e →
      q.Restore x (4*k) (q.after (q.after x a) e) r →
      Write x (some c) (a+e+r)

theorem markUnique {x : Row} {j m t u : Nat}
    (a : q.Marks j m x t) (b : q.Marks j m x u) : t=u := by
  induction m generalizing x t u with
  | zero => rw [Queue.Panel.Marks] at a b;omega
  | succ m ih =>
    rw [Queue.Panel.Marks] at a b
    obtain ⟨_,_,p,rfl,g⟩ := a
    obtain ⟨_,_,v,rfl,h⟩ := b
    have e := q.firstUnique p v
    cases e
    rw [ih g h]

theorem writeUnique {x : Row} {c : Option Counts} {t u : Nat}
    (h : Write x c t) (g : Write x c u) : t=u := by
  cases h with
  | idle => cases g;rfl
  | fresh z p a =>
    cases g with
    | fresh _ r v =>
      have e := q.unique p r
      rw [e] at a
      exact markUnique a v
    | last r _ _ => rw [nonempty r] at z;contradiction
  | last p a f =>
    cases g with
    | fresh z _ _ => rw [nonempty p] at z;contradiction
    | last r v w =>
      obtain ⟨rfl,rfl,rfl⟩ := determined p r
      have e := markUnique a v
      cases e
      rw [q.firstUnique f w]

end Rule30.Rotor.Front.Pair.Compass.Ring
