import Rule30.CouplerStripeBankQueryLock

/-! A flip of the ideal register forces a high pulse. The disturbed row must have repaired both control cells no later than the next tick. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

variable {x y : Row} {j : Int} {d t : Nat}

/-- A flip between ticks 1 and d+1 witnesses a real pulse. -/
theorem pulseSeen (g : ∀u, ray y u (j-1)=false)
    (f : ray y (d+1) j=(!ray y 1 j)) :
    ∃u,u<d ∧ ray y (u+1) (j-2)=true := by
  apply Classical.byContradiction
  intro bad
  have step (i : Nat) (l : i≤d) : ray y (i+1) j=ray y 1 j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : ray y (i+1) (j-2)=false := by
        cases v : ray y (i+1) (j-2)
        · rfl
        exact (bad ⟨i,l,v⟩).elim
      rw [(reference (g (i+1)) (g (i+2))).2,e,Bool.false_xor,ih (by omega)]
  rw [step d (by omega)] at f
  exact (show ∀b : Bool,b≠(!b) by decide) _ f

theorem samePrefix (p : Pair x y j) (f : ray y (d+1) j=(!ray y 1 j)) (l : d<t) :
    Agree j (ray x t) (ray y t) := by
  obtain ⟨u,h,g⟩ := pulseSeen p.guard f
  have a := (repaired p u g).after (t-(u+2))
  rw [←Carrier.add,←Carrier.add,show u+2+(t-(u+2))=t by omega] at a
  exact a

/-- A high within one further period sets the eastern marker.
Everything farther east was unrestricted at launch. -/
theorem light (p : Pair x y j) (f : ray y (d+1) j=(!ray y 1 j))
    (flip : ∀u,ray y (u+d) j=(!ray y u j)) (l : 2*d+2≤t) :
    ray x t (j+1)=true := by
  have point : ∃s,d<s ∧ s<t ∧ ray y s j=true := by
    cases v : ray y (d+1) j
    · exact ⟨d+1+d,by omega,by omega,by rw [flip,v];rfl⟩
    exact ⟨d+1,by omega,by omega,v⟩
  obtain ⟨s,b,u,e⟩ := point
  have a (k : Nat) (h : d<k) :
      ray x (k+1) (j+1)=(ray y k j || ray x k (j+1)) := by
    rw [Carrier.advance,show j+1-2=j-1 by omega,Int.add_sub_cancel,
      samePrefix p f h _ (by omega : j-1≤j),samePrefix p f h j (by omega),p.guard]
    simp [localRule]
  obtain ⟨v,rfl⟩ : ∃v,t=s+1+v := ⟨t-(s+1),by omega⟩
  clear l u
  induction v with
  | zero => rw [Nat.add_zero,a _ b,e];rfl
  | succ v ih =>
    rw [←Nat.add_assoc,a _ (by omega),ih,Bool.or_true]

end Rule30.WriteChain.Bank.Query
