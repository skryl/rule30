import Rule30.CouplerStripeRiseSeekOrder

/-! The first difference from the reference can fall on
a rank or in a gap. Only the former can signal. All earlier
rounds continue, with no new probes after the first stop. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m : Nat} {x : Row} {i r : Int}

theorem cut (p : Pivot.Enabled x) (d : Mismatch x 0 1 i) (q : Rank m r) :
    (More x m ↔ i<r) ∧
    (Signal x m ↔ i=r ∧ Visit x (tick (start m)) (i-1)) := by
  obtain ⟨j,v⟩ := visit p (pos m).1
  have h := check p q v
  have c := d.compare (v:=20) p q v (by have := (dates m).1;omega)
  rw [h.1,h.2]
  constructor
  · exact ⟨fun _ => by omega,c.1⟩
  constructor
  · intro w
    have g : i=r := by omega
    exact ⟨g,by rwa [g,←w]⟩
  rintro ⟨rfl,w⟩
  exact v.unique w

theorem test (p : Pivot.Enabled x) (d : Mismatch x 0 1 i) (m : Nat) :
    Fire x m ↔ Rank m i ∧ Visit x (tick (start m)) (i-1) := by
  obtain ⟨r,q⟩ := rank m
  rw [Fire,(cut p d q).2]
  constructor
  · rintro ⟨_,rfl,y⟩
    exact ⟨q,y⟩
  rintro ⟨t,y⟩
  refine ⟨?_,t.unique q,y⟩
  intro n l
  obtain ⟨j,h⟩ := rank n
  have := h.farther t (by omega)
  exact (cut p d h).1.mpr (by omega)

theorem silence (p : Pivot.Enabled x) (d : Mismatch x 0 1 i)
    (f : ¬∃m,Rank m i) (m : Nat) : ¬Fire x m :=
  fun t => f ⟨m,((test p d m).mp t).1⟩

theorem blank (m : Nat) : ¬Fire (frame seed 1) m := by
  have p := shifted Pivot.original 1
  obtain ⟨r,q⟩ := rank m
  have v := (Pair.Script.uncut 1 m).see (pos m).1 (Nat.le_refl m) ⟨20,(dates m).1⟩ q
  exact fun f => exclusive p m ⟨(check p q v).1.mpr rfl,f.2⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
