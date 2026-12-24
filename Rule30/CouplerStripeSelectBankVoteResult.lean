import Rule30.CouplerStripeSelectBankVoteLoop
import Rule30.CouplerStripeSelectBankVoteSensitivity
import Rule30.CouplerStripeSelectBankVotePhysical

/-! Every round reuses the actual two outputs. The
western sender, the receiver's stored bit, the emitted 01 pairs
and the right-moving return all occur on one Rule 30 trajectory. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Round (x : Row) (p q r : Bool) : Prop where
  entry : x 1=p ∧ x 3=q ∧ x 21=r
  write : Operation x p q r
  signals : Holds (right x 15) (high p q r) (low q r) r
  reused : right x 2048 1=ray x 15 31 ∧ right x 2048 3=ray x 15 33
  direct : Direct (right x 15) 1 ∧ Direct (right x 15) 3
  reset : Shared 4 (right x 2048) x
  next : Active (right x 2048) (high p q r) (low q r) r

variable {x : Row} {p q r : Bool}

theorem round (h : Active x p q r) : Round x p q r := by
  have n := next h
  obtain ⟨z,g,v⟩ := h
  have a := real g v
  have t := received g
  have y := (linked t).2.2
  obtain ⟨l,m,_⟩ := controls (ports (returnAt g))
  exact ⟨pins g,a,t,⟨l.trans a.output.1.symm,m.trans a.output.2.symm⟩,y,fixed g,n⟩

theorem physical (x : Row) (k t : Nat) (i : Int) :
    ray (stage x k) t i=
      Rule30.run x (2048*k+t) (↑(2048*k:Nat)+i-↑t) := by
  have f := Switch.Register.west (stage x k) t (i-2*↑t)
  rw [show i-2*↑t+2*↑t=i by omega,stage,←Switch.Register.add] at f
  rw [stage,←f]
  unfold right
  rw [show i-2*↑t+↑(2048*k+t:Nat)=↑(2048*k:Nat)+i-↑t by omega]

theorem forever (p q r : Bool) (k : Nat) :
    let x := seed p q r
    let v := run p q r k
    Round (stage x k) v.1 v.2 r ∧
    number (stage x k 1) (stage x k 3)=(number p q+k*(2+r.toNat))%4 ∧
    stage x (k+1) 1=ray (stage x k) 15 31 ∧
    stage x (k+1) 3=ray (stage x k) 15 33 := by
  have a := round (visits (active p q r) k)
  dsimp only
  refine ⟨a,?_,?_⟩
  · rw [a.entry.1,a.entry.2.1,addition]
  rw [nextStage]
  exact a.reused

end Rule30.WriteChain.Select.Bank.Vote
