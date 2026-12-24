import Rule30.CouplerStripeSelectMailboxCopies

/-! Any fixed number of disjoint receivers can keep copying on a common schedule until an independently located record arrives. The address and data are chosen after the copy schedule. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem spread (distance count : Nat) :
    ∃t p : Nat,0<p ∧ ∃f : Nat → Int,∃prior polarity : Bool,
      (∀i : Nat,i<count → 29+↑distance≤f i) ∧
      (∀i j : Nat,i<j → j<count → f i+4≤f j) ∧
      ∀w : Tape,∀k : Nat,∀v : Data,first w k v → ∀a b : Bool,
        let x := row a b w
        (∀n i : Nat,i<count → t+p*n+1<date k →
          ray x (t+p*n) (f i)=prior ∧
          ray x (t+p*n+1) (f i)=(polarity ^^ Logic.q a b)) ∧
        alert x k ∧ ∀n, Track (read x (span k*n+scan k) (front k)) (Logic.q a b) v := by
  obtain ⟨t,p,q,f,old,s,l,d,r⟩ := Logic.broadcast distance count
  refine ⟨t,p,q,f,old,s,l,d,?_⟩
  intro w k v g a b
  refine ⟨?_,fire a b g,periodic (launch a b g)⟩
  intro n i h u
  have e := l i h
  unfold date scan at u
  rw [ahead g _ _ _ _ (by unfold front;omega),ahead g _ _ _ _ (by unfold front;omega)]
  exact r n i h a b

theorem horizon (t p rounds minimum : Nat) :
    ∃k : Nat,minimum≤k ∧ ∀n : Nat,n<rounds → t+p*n+1<date k := by
  refine ⟨minimum+t+p*rounds,by omega,?_⟩
  intro n h
  have e := Nat.mul_le_mul_left p (Nat.le_of_lt h)
  unfold date scan
  omega

end Rule30.WriteChain.Select.Mailbox
