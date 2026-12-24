import Rule30.CouplerStripeSelectMailboxAlarm
import Rule30.CouplerStripeSelectMailboxCycle

/-! Five literal pins determine three connected writes. The first occupied record is recognizable locally. The whole instruction repeats on its original east-moving frame. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {w : Tape} {k : Nat} {v : Data}

theorem operation (a b : Bool) (g : first w k v) :
    let x := row a b w
    let j := front k
    let q := Logic.q a b
    alert x k ∧ x j=v.c ∧ x (j-1)=v.d ∧ x (j-2)=v.e ∧
      ∀n,Shared (j-3) (right x (span k*n)) x ∧
        Track (read x (span k*n+scan k) j) q v := by
  have h := launch a b g
  obtain ⟨_,e,d,c⟩ := raw v
  exact ⟨fire a b g,by simpa [show front k-3+↑(3:Nat)=front k by omega] using (h.1 3 (by decide)).trans c,
    by simpa only [show front k-3+↑(2:Nat)=front k-1 by omega] using (h.1 2 (by decide)).trans d,
    by simpa only [show front k-3+↑(1:Nat)=front k-2 by omega] using (h.1 1 (by decide)).trans e,
    fun n => ⟨(cycle h).times n,periodic h n⟩⟩

theorem actions (a b : Bool) (g : first w k v) (n : Nat) :
    let x := row a b w
    let j := front k
    let t := span k*n+date k
    let q := Logic.q a b
    let r := v.c ^^ q
    right x t j=r ∧ right x t (j-1)=v.d ∧ right x t (j-2)=old v ∧
    right x (t+1) (j-2)=(old v ^^ (v.d || r)) ∧
    right x (t+2) j=r ∧ right x (t+2) (j-1)=(v.d ^^ r) := by
  obtain ⟨_,_,_,e,d,c,_,_,f,_,_,_,i,j⟩ := periodic (launch a b g) n
  simp only [read,show front k-3+↑(3:Nat)=front k by omega,
    show front k-3+↑(2:Nat)=front k-1 by omega,show front k-3+↑(1:Nat)=front k-2 by omega] at e d c f i j
  dsimp only [date]
  rw [←Nat.add_assoc,show span k*n+scan k+16+1=span k*n+scan k+17 by omega,
    show span k*n+scan k+16+2=span k*n+scan k+18 by omega]
  exact ⟨c,d,e,f,j,i⟩

end Rule30.WriteChain.Select.Mailbox
