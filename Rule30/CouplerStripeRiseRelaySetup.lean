import Rule30.CouplerStripeRiseScriptResult
import Rule30.CouplerStripeRisePayloadResult

/-! Choose an adjacent gap. Either zero or one tick of
initial phase makes both adjacent cells of the reference row high
after the half-period, and both low on the unshifted comparison. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev seed := Depth.base true

structure Setup (m : Nat) (i : Int) (e : Nat) : Prop where
  rank : Rank m i
  gap : Hole m (i-1)
  phase : e≤1
  high : right seed (Rise.pulse m+e) (i-1)=true

variable {m n e : Nat} {i j : Int}

theorem low (h : e≤1) (l : i< -2) : right seed e i=false := by
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · rw [Switch.Register.start]
    exact Depth.origin _ _ (by omega)
  rw [show 1=0+1 by rfl,Switch.Register.advance,Switch.Register.start]
  simp [seed,Depth.origin true i (by omega),Depth.origin true (i+1) (by omega),
    Depth.origin true (i+2) (by omega)]

theorem eastern (r : Rank m i) : Cycle seed (i+1) (Rise.pulse m) := by
  obtain ⟨k,a,g,rfl⟩ := r
  exact Depth.prefixCycle g.2

theorem select (r : Rank m i) (d : Hole m (i-1)) : ∃e,Setup m i e := by
  cases f : right seed (Rise.pulse m) (i-1) with
  | true => exact ⟨0,r,d,by decide,f⟩
  | false =>
    have g := opposite r 0
    rw [Nat.add_zero,Switch.Register.start,Depth.origin _ _ (by have := r.depth;omega)] at g
    refine ⟨1,r,d,by decide,?_⟩
    rw [Switch.Register.advance,Int.sub_add_cancel,g,f]
    rfl

theorem supply (m : Nat) : ∃n i e,m≤n ∧ n≤m+1 ∧ Setup n i e := by
  obtain ⟨i,a⟩ := rank m
  obtain ⟨j,b⟩ := rank (m+1)
  have w := a.next b
  by_cases d : j<i-1
  · obtain ⟨e,h⟩ := select a ⟨⟨_,a,by omega⟩,_,b,d⟩
    exact ⟨_,_,_,by omega,by omega,h⟩
  rw [show j=i-1 by omega] at b
  obtain ⟨r,k⟩ := rank (m+2)
  have l := gap a b k
  obtain ⟨e,h⟩ := select b ⟨⟨_,b,by omega⟩,_,k,by omega⟩
  exact ⟨_,_,_,by omega,by omega,h⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
