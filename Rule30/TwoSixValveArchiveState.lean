import Rule30.TwoSixValveArchiveRestore

/-!
Semantic invariant for any ordinary dual checkpoint, including a
restart with an arbitrary valid amount of physical zero padding.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Output)
open Dual (Encodes Dispatch)
variable {m : Nat}

def State (s : Board) (u : Machine m) (c : Ray.State m) :=
  ∃ a, Encodes s u a ∧ Finite.view a=Six.encode c

variable {s : Board} {u v : Machine m} {p : Table m} {c : Ray.State m} {n : Nat}

theorem state (h : Calibrated s) (r : Head s) (g : Dual.Reach s p c n u) :
    State s u (iterateSource (Two.step p) c n) := by
  have x := Dual.represented h r g
  obtain ⟨a,b,_⟩ := Finite.record p c n
  exact ⟨_,x,by rw [Finite.view,Six.encode,Pipe.active,a,b]⟩

theorem State.pc (g : State s u c) : u.pc=c.pc := by
  obtain ⟨_,h,e⟩ := g
  exact h.pc.trans (congrArg Six.State.pc e)

theorem State.step (r : Head s) (g : State s u c) (p : Table m) :
    ∃ v, Dispatch s p u v ∧ State s v (Two.step p c) ∧
      (Output s v true ↔ Two.stopped p (Two.step p c)) := by
  obtain ⟨a,h,e⟩ := g
  obtain ⟨v,t,x,y⟩ := h.step r p
  have q : Finite.view (Finite.step p a)=Six.encode (Two.step p c) := by
    rw [Finite.tick,e,Six.action]
  have b : (Finite.step p a).1=(Two.step p c).pc := congrArg Six.State.pc q
  rw [b] at y
  rw [Two.stopped,←Grid.bit_iff]
  exact ⟨v,t,⟨_,x,q⟩,fun f => y.unique f,fun j => by rw [j] at y;exact y⟩

theorem State.next (r : Head s) (g : State s u c) (t : Dispatch s p u v) :
    State s v (Two.step p c) ∧ (Output s v true ↔ Two.stopped p (Two.step p c)) := by
  obtain ⟨_,f,z⟩ := g.step r p
  rw [t.unique f]
  exact z

theorem State.earlier (g : State s u c) (t : Dispatch s p u v) : Earlier s u v :=
  Archive.earlier g.choose_spec.1 t

theorem State.later (g : State s u c) (t : Dispatch s p u v) : u.port.now<v.port.now :=
  Dual.Pulse.later t g.choose_spec.1.record.choose_spec.1.valid

theorem State.raw (g : State s u c) :
    (s.after u.port.now).read (Dual.offset u)=decide (c.x=0) ∧
    (s.after u.port.now).read (Dual.offset u+2)=decide (0<c.y) := by
  obtain ⟨a,h,e⟩ := g
  have q : data a.2=digit (Prime.pack c.x c.y) := congrArg Six.State.data e
  have r := (first_digit h).2
  have k := h.valid.2 0
  obtain ⟨x,y⟩ := Six.first c.x c.y
  rw [←q] at x y
  rw [←Nat.add_zero (Dual.offset u),r 0 (by decide),Nat.add_zero,r 2 (by decide),
    Dual.low k,Dual.high k]
  constructor <;> apply decide_eq_decide.mpr <;> omega

end Rule30.Two.Six.Valve.Archive
