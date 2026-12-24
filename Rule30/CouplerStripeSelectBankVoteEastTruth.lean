import Rule30.CouplerStripeSelectBankVoteEastBranch

/-! All eight settings of the two computed bits and
one independent target can be tested with initial changes at
three sites. The eastern word is held fixed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Case (x y : Row) (s k : Nat) (a p q v w z : Bool) (r : Nat) (b : Bool) : Prop where
  patch : Patch x y k 3
  branch : Branch y s k a p q r b
  first : Rise.first y s k a=v
  second : Rise.second y s k a=w
  third : Rise.target y (s+s) k=z
  operation : Rise.target y (s+s+1) k=(z ^^ Rise.combine v w p q)
  active : Rise.combine v w p q=true → r=k+1 ∧ Rise.first y (s+s) r b=(!z)
  skipped : Rise.combine v w p q=false → k+1<r ∧ ((r=k+2 ∧ b=true) ↔ z=true)

variable {x : Row} {k s : Nat} {a p q : Bool}

theorem inputs (x : Row) (s k : Nat) (a v w z : Bool) :
    ∃y,Patch x y k 3 ∧ Rise.first y s k a=v ∧
      Rise.secondary y (Rise.start s k a) k=(w ^^ v) ∧ Rise.target y (s+s) k=z := by
  obtain ⟨u,g,b,c⟩ := Flow.setTwo x (Depth.slot k) (Rise.start s k a) (w ^^ v) v
  obtain ⟨y,h,d⟩ := Flow.setOne u (Depth.slot k-2) (s+s) z
  have f : Shared (Depth.slot k-1) y u := fun _ l => h _ (by omega)
  refine ⟨y,?_,?_,(f.after _ _ (by omega)).trans b,d⟩
  · intro i l
    rw [h i (by unfold Flow.site at l;omega)]
    exact g i (by unfold Flow.site at *;omega)
  rw [Rise.readFirst,Rise.primary]
  exact (f.after _ _ (by omega)).trans c

theorem truth (h : Supports x s k a p q) (v w z : Bool) :
    ∃y r b,Case x y s k a p q v w z r b := by
  obtain ⟨y,f,d,i,u⟩ := inputs x s k a v w z
  obtain ⟨r,b,c⟩ := h _ _ f
  have t := c.source.output
  rw [i,d,show (w ^^ v ^^ v)=w from (show ∀p q : Bool,(p ^^ q ^^ q)=p by decide) _ _] at t
  have l := c.selects
  have g := c.operation
  rw [Rise.signal,d,t] at l g
  rw [u] at g
  refine ⟨y,r,b,f,c,d,t,u,g,?_,?_⟩
  · intro e
    have m := l.mpr e
    rw [e,Bool.xor_true] at g
    exact ⟨m,(c.delivers m).trans g⟩
  intro e
  have y' : r≠k+1 := fun j => Bool.noConfusion (e.symm.trans (l.mp j))
  have y'' : k+1<r := by have := c.moves;omega
  have m := Rise.oneMore c.next.scan.address y''
  rw [u] at m
  exact ⟨y'',m⟩

end Rule30.WriteChain.Select.Bank.Vote.East
