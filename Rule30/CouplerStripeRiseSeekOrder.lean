import Rule30.CouplerStripeRiseSeekProbe

/-! On enabled rows each comparison recognizes the marker
of the reference rank or its immediate neighbor. The flight
deadline is automatic in both of these cases. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m : Nat} {x : Row} {i j r : Int}

theorem check (p : Pivot.Enabled x) (q : Rank m r) (a : Visit x (tick (start m)) i) :
    (More x m ↔ i=r) ∧ (Signal x m ↔ i=r-1) := by
  have l := pos m
  obtain ⟨j,b⟩ := visit p (show 0<finish m by omega)
  have c := Stop.compare (v:=9) p a b rfl q
  rw [travel p a b,signal p a b]
  constructor
  · exact ⟨fun h => c.2.1.mp h.2,fun e =>
      ⟨Pair.Script.quick (Pair.Script.small (e.symm ▸ q) (by omega)) _,c.2.1.mpr e⟩⟩
  constructor
  · rintro ⟨_,e⟩
    have := c.1.mp (by omega)
    omega
  intro h
  obtain ⟨k,y⟩ := rank (m+1)
  have u := q.next y
  have f := c.1.mp (by omega)
  have w := Pair.Script.short (j:=i) (Pair.Script.small (m:=m) y (by omega)) (by omega)
  exact ⟨Pair.Script.quick w _,by omega⟩

theorem exclusive (p : Pivot.Enabled x) (m : Nat) : ¬(More x m ∧ Signal x m) := by
  obtain ⟨i,v⟩ := visit p (pos m).1
  obtain ⟨r,q⟩ := rank m
  have f := check p q v
  rw [f.1,f.2]
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
