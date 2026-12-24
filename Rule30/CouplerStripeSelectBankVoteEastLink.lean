import Rule30.CouplerStripeSelectBankVoteEastScan

/-! The first transfer really occurs within five ticks
of the write. The original two-output measurement therefore
works unchanged, although site 31 need no longer be a beacon. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def pause (x : Row) (s k : Nat) (a : Bool) :=
  Flow.wait x 31 (Depth.slot k) (Rise.start s k a)

structure Link (x : Row) (s k : Nat) (a : Bool) : Prop where
  scan : Scan (right x s) k a
  answer : Rise.first x s k a=(!Depth.data (right x s) k)
  gate : Flow.Transfer x (Depth.slot k) (Rise.start s k a) (pause x s k a)
  short : pause x s k a≤4
  output : Rise.second x s k a=
    (Rise.secondary x (Rise.start s k a) k ^^ Rise.first x s k a)

variable {x : Row} {s k : Nat} {a : Bool}

theorem low (z : Scan (right x s) k a) :
    ∃d : Nat,d≤4 ∧ right x (Rise.start s k a+d) (Depth.slot k+1)=false := by
  by_cases e : ∃d : Nat,d≤4 ∧ right x (Rise.start s k a+d) (Depth.slot k+1)=false
  · exact e
  obtain ⟨d,l,u,h⟩ := z.support
  rw [←Switch.Register.add] at h
  have f : Flow.Flat x (Depth.slot k+1) (Rise.start s k a) (d-1+1) true := by
    intro i w
    cases g : right x (Rise.start s k a+i) (Depth.slot k+1) with
    | true => rfl
    | false => exact False.elim (e ⟨i,by omega,g⟩)
  have r := Flow.forced f
  rw [show d-1+1=d by omega] at r
  exact False.elim (Bool.noConfusion (h.symm.trans r))

theorem follows (x : Row) (s k : Nat) (a : Bool) :
    Rise.follow x s k a=Flow.endAt (Rise.start s k a) (pause x s k a) := by
  rw [Rise.follow,Flow.date,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]
  rfl

theorem linked (z : Scan (right x s) k a) : Link x s k a := by
  obtain ⟨d,u,f⟩ := low z
  have g : Flow.First x (Depth.slot k) (Rise.start s k a) (pause x s k a) :=
    Flow.first ⟨d,by have := Flow.negative k;omega,f⟩
  have t := Flow.transfer g
  refine ⟨z,(Flow.initial ..).trans z.written,t,?_,?_⟩
  · by_cases b : pause x s k a≤4
    · exact b
    have y := g.waiting d (by omega)
    rw [f] at y
    contradiction
  rw [Rise.readSecond,Rise.readFirst,follows]
  exact t.copied

theorem time (h : Link x s k a) (u : k+11≤s) :
    Rise.start s k a<Rise.follow x s k a ∧ Rise.follow x s k a<s+s := by
  have v := h.short
  have p : Rise.start s k a≤s+k+4 := by
    cases a <;> simp [Rise.start,Flow.begin,Depth.finish] <;> omega
  rw [follows,Flow.endAt]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East
