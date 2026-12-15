import Rule30.TwoSixValveSquareRepair

/-!
Resume ordinary dual dispatches after the recovery. There are no
interventions in this continuation. Every checkpoint, alarm and
following two-register instruction has the revised semantics.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Output)
open Dual (Encodes Dispatch)
variable {m : Nat}

inductive Continue (s : Board) (p : Table m) (u : Machine m) : Nat → Machine m → Prop where
  | zero : Continue s p u 0 u
  | more {n v q} : Continue s p u n v → Dispatch s p v q → Continue s p u (n+1) q

def alarmAfter (s : Board) (p : Table m) (u : Machine m) :=
  ∃ n q, Continue s p u (n+1) q ∧ Output s q true

variable {s : Board} {p : Table m} {c : Ray.State m} {u v q : Machine m} {n : Nat}

theorem Continue.unique (g : Continue s p u n v) (a : Continue s p u n q) : v=q := by
  induction g generalizing q with
  | zero => cases a;rfl
  | more _ t ih =>
    cases a with
    | more e r => rw [←ih e] at r;exact t.unique r

theorem Continue.valid (r : Head s) (g : Encodes s u (start c)) (a : Continue s p u n v) :
    Encodes s v (active p c n) := by
  induction a with
  | zero => exact g
  | more _ t ih =>
    obtain ⟨_,f,k,_⟩ := ih.step r p
    rw [t.unique f,active,Log.next_step]
    exact k

theorem continues (r : Head s) (p : Table m) (g : Encodes s u (start c)) (n : Nat) :
    ∃ v, Continue s p u n v := by
  induction n with
  | zero => exact ⟨_,.zero⟩
  | succ n ih =>
    obtain ⟨_,y⟩ := ih
    obtain ⟨_,t,_⟩ := (y.valid r g).step r p
    exact ⟨_,y.more t⟩

theorem Continue.report (r : Head s) (g : Encodes s u (start c)) (a : Continue s p u (n+1) v) :
    Output s v true ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  cases a with
  | more y t =>
    obtain ⟨_,f,_,l⟩ := (y.valid r g).step r p
    rw [t.unique f]
    rw [active,←Log.next_step (Finite.step p)] at l
    change Output s _ (Grid.bit p (active p c (n+1)).1) at l
    rw [(visible p c (n+1)).1] at l
    rw [Two.stopped,←Grid.bit_iff]
    exact ⟨fun v => l.unique v,fun e => by rw [e] at l;exact l⟩

theorem alarm_after (r : Head s) (g : Encodes s u (start c)) :
    Halts (Two.step p) (Two.stopped p) c ↔ alarmAfter s p u := by
  constructor
  · rintro ⟨n,y⟩
    obtain ⟨v,a⟩ := continues r p g (n+1)
    have z := Two.fixed y 1
    rw [iterateSource,iterateSource] at z
    exact ⟨n,v,a,(a.report r g).mpr (by rw [Log.next_step,z];exact y)⟩
  rintro ⟨n,v,a,b⟩
  exact ⟨n+1,(a.report r g).mp b⟩

theorem again {u v : Machine (count m)} (r : Head s) (g : Encodes s u (start (config c)))
    (t : Continue s (table p) u (2*n) v) :
    Represents s v (iterateSource (Two.step p) c n) := by
  have e := t.valid r g
  obtain ⟨a,b⟩ := state p c n
  exact ⟨e.pc.trans a,_,e,b⟩

theorem Restored.correct {v q : Machine (count m)} {z : Track.Line} {d r : Nat}
    (e : Restored s (table p) v z d c r q) :
    Halts (Two.step p) (Two.stopped p) (revised (table p) v c r) ↔
    alarmAfter (changed s (table p) v z d) (table p) q := by
  rw [halts]
  exact alarm_after e.edge.headed e.data

end Rule30.Two.Six.Valve.Square
