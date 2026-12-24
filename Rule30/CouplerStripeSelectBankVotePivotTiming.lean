import Rule30.CouplerStripeSelectBankVotePivotWrite
import Rule30.CouplerStripeSelectBankVotePivotGate

/-! The physical answer determines the delay in the
outgoing transfer chain immediately after the first handoff.
The very same condition will choose a nearby address. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {c : Bool} {s k : Nat} {a : Bool}

def Edge (x : Row) := ∃m,Flow.Edge x m

theorem link (h : State x false c) (e : Edge x)
    (r : Shared 0 (right x s) (Depth.base true))
    (l : 5≤k) (z : Depth.Scan (right x s) true k a) : Flow.Link x s k true a := by
  obtain ⟨m,g⟩ := e
  exact ⟨z,(Flow.initial ..).trans (Depth.corrected z r (Or.inl l)),
    Flow.live (Flow.inherits (Flow.beacon true) h.fixed (by decide))
      (by have := Flow.negative k;omega) g _⟩

theorem east {b : Bool} (h : State x b c) : Shared 0 x (Depth.base true) :=
  fun i l => h.fixed _ (by omega)

theorem timing (h : State (right x s) true c)
    (r : Flow.Link x s 6 true false) :
    Flow.pause x 31 (Depth.slot 6) (s+9) 0=1 ∧
      (Fork.nextWait x s 6 false=0 ↔ c=true) := by
  have z := gate h
  have hold := z.hold
  obtain ⟨low,y⟩ := z.opens rfl
  rw [←Switch.Register.add] at hold low y
  have f : Flow.First x (Depth.slot 6) (s+9) 1 := by
    refine ⟨?_,low⟩
    intro u l
    rw [show u=0 by omega,Nat.add_zero]
    exact hold
  have m := (r.chain.issued 0).toFirst
  rw [Flow.site,Int.natCast_zero,Int.sub_zero,Flow.date] at m
  have d := Flow.same m f
  refine ⟨d,?_⟩
  have i := (r.chain.issued 1).toFirst
  rw [Flow.nextDate,Flow.date,d,Flow.endAt] at i
  have j := Flow.immediate i
  rw [show Flow.site (Depth.slot 6) 1+1= -13 by decide,
    show Flow.begin s 6 false+1+1=s+11 by unfold Flow.begin Depth.finish;simp,y] at j
  exact j.trans (show (!c)=false ↔ c=true by simp)

end Rule30.WriteChain.Select.Bank.Vote.Pivot
