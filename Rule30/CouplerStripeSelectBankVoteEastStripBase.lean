import Rule30.CouplerStripeSelectBankVoteEastStripLoop

/-! The leftmost high at zero is fixed in the frame. No
restriction on the eastern continuation is needed. The period and
initial waiting time are both bounded in terms of the width. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray

variable {x : Row}

theorem fixed (h : Flow.Edge x 0) (t : Nat) : Flow.Edge (ray x t) 0 := by
  have z := Flow.edge h t
  constructor
  · rw [ray]
    exact z.1
  intro i l
  rw [ray]
  exact z.2 _ (by omega)

theorem initial (h : Flow.Edge x 0) : Loop x 0 0 1 := by
  intro i l
  by_cases e : i=0
  · rw [e,(fixed h _).1,(fixed h _).1]
  rw [(fixed h _).2 _ (by omega),(fixed h _).2 _ (by omega)]

theorem base (h : Flow.Edge x 0) (m : Nat) :
    Loop x ↑m (2^m-1) (2^m) := by
  induction m with
  | zero => simpa using initial h
  | succ m ih =>
    have : 0<(2:Nat)^m := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_two,show (2:Nat)^m+2^m-1=2^m-1+2^m by omega,
      Int.natCast_add,Int.natCast_one]
    exact grow ih

theorem two (h : Flow.Edge x 0) (m t : Nat) :
    ∃u : Nat,t≤u ∧ u≤t+m ∧ (ray x u ↑m=true ∨ ray x u (↑m+1)=true) := by
  induction m with
  | zero =>
    exact ⟨t,Nat.le_refl _,Nat.le_refl _,Or.inl (by rw [Int.natCast_zero,(fixed h _).1])⟩
  | succ m ih =>
    obtain ⟨u,l,v,w⟩ := ih
    rw [Int.natCast_add,Int.natCast_one]
    by_cases b : ray x u (↑m+1)=true ∨ ray x u (↑m+1+1)=true
    · exact ⟨u,l,by omega,b⟩
    refine ⟨u+1,by omega,by omega,Or.inr ?_⟩
    have e := w.resolve_right (fun z => b (Or.inl z))
    have z : ray x u (↑m+1)=false := by cases y : ray x u (↑m+1) <;> simp_all
    have y : ray x u (↑m+1+1)=false := by cases g : ray x u (↑m+1+1) <;> simp_all
    rw [Carrier.advance,show (↑m:Int)+1+1-2=↑m by omega,Int.add_sub_cancel,e,z,y]
    rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
