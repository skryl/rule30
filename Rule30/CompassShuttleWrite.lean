import Rule30.CompassShuttleHalf

/-!
For a nonempty survivor, the cursor starts right, turns left at the
last pop, turns right after the prescribed number of clearances, and
returns to its own origin. There is no old band argument.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open Pulse (Word)
open Ring (body scale row launch)
open HeadPilot (q live)

structure Counts where
  fresh : Nat
  reverse : Nat

def table (v : Word) : Option Counts :=
  if v=[] then none else some ⟨body v-12,half v⟩

inductive Write : Row → Option Counts → Nat → Prop
  | idle {x} : Write x none 0
  | fresh {x c j t} : x 2=true → q.touch x (4*j) → q.Marks (4*j) c.fresh x t →
      Write x (some c) t
  | sweep {x c k a e r} :
      Find x k a → q.Marks (4*k) c.reverse (q.after x a) e →
      Dock a e r → Write x (some c) (a+e+r)

theorem active {x : Row} {k a : Nat} (h : Find x k a) : x 2=false := by
  obtain ⟨_,s⟩ := found.mp h
  exact Ring.nonempty s

theorem deterministic {x : Row} {c : Option Counts} {t u : Nat}
    (a : Write x c t) (b : Write x c u) : t=u := by
  cases a with
  | idle => cases b;rfl
  | fresh z p r =>
    cases b with
    | fresh _ g s =>
      rw [q.unique p g] at r
      exact Ring.markUnique r s
    | sweep f _ _ => rw [active f] at z;contradiction
  | sweep f g h =>
    cases b with
    | fresh z _ _ => rw [active f] at z;contradiction
    | sweep s p v =>
      obtain ⟨rfl,rfl⟩ := unique f s
      rw [elapsed h,elapsed v,Ring.markUnique g p]

theorem transfer (j : Nat) (u : Word) (b : Bool) {v : Word} (h : v≠[]) :
    Write (row j (u++[b])) (table v) (2*(scale (j+u.length)*half v)) := by
  let k := j+u.length
  obtain ⟨a,f,g,r⟩ := through j u b
  have z := dock (Nat.lt_trans r (long k h))
  rw [table,if_neg h,←elapsed z]
  refine .sweep f ?_ z
  rw [g]
  exact (Ring.marks (Nat.dvd_mul_right ..) _ _).mpr rfl

theorem append (j : Nat) (w v : Word) :
    ∃ t, Write (row j w) (table v) t ∧ launch j w+t=launch j (w++v) := by
  by_cases h : v=[]
  · rw [h,table,if_pos rfl,List.append_nil]
    exact ⟨0,.idle,rfl⟩
  by_cases z : w=[]
  · rw [z,List.nil_append,table,if_neg h]
    obtain ⟨e,u,r⟩ := Ring.straight j 13 (body v+1) (by have := Ring.large h;omega)
    rw [show body v+1-13=body v-12 by omega] at u
    exact ⟨e,.fresh (Ring.empty ..) (Ring.touch ..) u,r⟩
  obtain ⟨u,b,rfl⟩ := Ring.final w z
  rw [List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,transfer j u b h,offset j u b h⟩

theorem sameTime (j : Nat) (w v : Word) (t : Nat) :
    Write (row j w) (table v) t ↔ Ring.Write (row j w) (Ring.table v) t := by
  obtain ⟨a,f,h⟩ := append j w v
  obtain ⟨b,g,r⟩ := Ring.append j w v
  have e : a=b := by omega
  subst b
  exact ⟨fun p => (deterministic f p) ▸ g,fun p => (Ring.writeUnique g p) ▸ f⟩

end Rule30.Rotor.Front.Pair.Compass.Shuttle
