import Rule30.CompassBeamProbe

/-!
Fresh and nonempty appends use the same first-mismatch pair.
A nonempty survivor first reaches the physical empty signal.
There is no reflected cursor and no saved survivor band.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Beam
open HeadPilot (q)
open Pulse (Word)
open Ring (row scale launch body)
open Shuttle (Counts table Find)

inductive Write : Row → Option Counts → Nat → Prop
  | idle {x} : Write x none 0
  | fresh {x c t} : x 2=true → Probe x 0 c.fresh 26 t → Write x (some c) t
  | sweep {x c k a t} :
      Find x k a → Probe x a c.reverse 208 t → Write x (some c) t

theorem deterministic {x : Row} {c : Option Counts} {t u : Nat}
    (a : Write x c t) (b : Write x c u) : t=u := by
  cases a with
  | idle => cases b;rfl
  | fresh z p =>
    cases b with
    | fresh _ g => exact probeUnique p g
    | sweep f _ => rw [Shuttle.active f] at z;contradiction
  | sweep f g =>
    cases b with
    | fresh z _ => rw [Shuttle.active f] at z;contradiction
    | sweep s p =>
      rw [(Shuttle.unique f s).2] at g
      exact probeUnique g p

theorem append (j : Nat) (w v : Word) :
    ∃ t, Write (row j w) (table v) t ∧ launch j w+t=launch j (w++v) := by
  by_cases h : v=[]
  · rw [h,table,if_pos rfl,List.append_nil]
    exact ⟨0,.idle,rfl⟩
  rw [table,if_neg h]
  by_cases z : w=[]
  · rw [z,List.nil_append]
    refine ⟨scale j*(body v-12),.fresh (Ring.empty ..) (vacant ..),?_⟩
    rw [Ring.tip,←Nat.mul_add,show 13+(body v-12)=body v+1 by have := Ring.large h;omega]
    rfl
  obtain ⟨u,b,rfl⟩ := Ring.final w z
  obtain ⟨_,a,p⟩ := loaded j u b h
  rw [List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,.sweep a p,Shuttle.offset j u b h⟩

theorem sameTime (j : Nat) (w v : Word) (t : Nat) :
    Write (row j w) (table v) t ↔ Ring.Write (row j w) (Ring.table v) t := by
  obtain ⟨a,f,h⟩ := append j w v
  obtain ⟨b,g,r⟩ := Ring.append j w v
  have e : a=b := by omega
  subst b
  exact ⟨fun p => (deterministic f p) ▸ g,fun p => (Ring.writeUnique g p) ▸ f⟩

end Rule30.Rotor.Front.Pair.Compass.Beam
