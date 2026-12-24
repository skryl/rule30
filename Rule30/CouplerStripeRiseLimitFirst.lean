import Rule30.CouplerStripeRiseStopResult

/-! The clock when the deepest marker is first seen determines
all possible reports. Every later visit to the marker reports.
The time of the report includes the actual flag flight. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def flight (r : Int) := (1-r).toNat/2

structure Begins (x : Row) (i : Int) (s : Nat) : Prop where
  maximum : Last x i
  pos : 0<s
  visit : Visit x (tick s) i
  first : ∀u,0<u → Visit x (tick u) i → s≤u

variable {x : Row} {i j : Int} {t u s : Nat}

theorem time (k : Nat) (a : Bool) : flight (spot k a)=k := by
  cases a <;> simp [flight,spot] <;> omega

theorem equal (a : Last x i) (b : Last x j) : i=j := by
  have := a.2 j b.1
  have := b.2 i a.1
  omega

theorem minimal (a : Last x i) : ∃s,Begins x i s := by
  obtain ⟨s,l,u⟩ := a.1
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases e : ∃j : Nat,j<s ∧ 0<j ∧ Visit x (tick j) i
    · obtain ⟨j,d,p,b⟩ := e
      exact ih j d p b
    exact ⟨s,a,l,u,fun j g y => by by_cases w : j<s;exact False.elim (e ⟨j,w,g,y⟩);omega⟩

theorem sitting (p : Pivot.Enabled x) (h : Begins x i s) :
    ∃k a,Track.Follow x (tick s) k a ∧ spot k a=i := by
  have c : Track.Clock x (tick s) := (Track.exactClock p _).mpr ⟨s,h.pos,rfl⟩
  obtain ⟨k,a,g⟩ := start p
  obtain ⟨w,j,b,l,z,d⟩ := chase p g c h.visit (Track.first p c)
  obtain ⟨f,_,v⟩ := actual p z
  obtain ⟨n,q,e⟩ := (Track.exactClock p _).mp f
  subst w
  have y := h.maximum.2 _ ⟨_,q,v⟩
  have r : spot j b=i := by omega
  rw [r] at v
  have := h.first n q v
  unfold Track.index tick at l
  have m : n=s := by omega
  subst n
  exact ⟨j,b,z,r⟩

theorem reading (p : Pivot.Enabled x) (h : Begins x i s) (t : Nat) :
    Report x t ↔ ∃u,s<u ∧ Visit x (tick u) i ∧ t=tick u+flight i := by
  constructor
  · rintro ⟨v,k,a,w,y⟩
    have e := equal (sound p w y) h.maximum
    obtain ⟨f,l,u⟩ := actual p w.record
    obtain ⟨q,r,b⟩ := tieFrom y
    subst t
    have checked := (tie p b.1 (by omega)).mp y
    rw [e] at u checked
    obtain ⟨n,g,rfl⟩ := (Track.exactClock p _).mp f
    obtain ⟨m,d,rfl⟩ := (Track.exactClock p _).mp b.1
    have r := w.later
    have z := h.first n g u
    unfold Track.index at r
    exact ⟨m,by omega,checked,by rw [←e,time];rfl⟩
  rintro ⟨m,d,g,rfl⟩
  obtain ⟨k,a,u,rfl⟩ := sitting p h
  have l := (actual p u).2.1
  have c : Track.Clock x (tick m) := (Track.exactClock p _).mpr ⟨m,by omega,rfl⟩
  rw [time]
  exact ⟨_,k,a,⟨u,by unfold tick;omega,fun v _ _ => quiet p h.maximum (by omega) v⟩,
    (tie p c (by omega)).mpr g⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
