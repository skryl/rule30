import Rule30.CouplerStripeSelectMailboxTable

/-! The blank eastern exterior gives a return for the entire region of the instruction. All three writes and their actual inputs repeat on the same moving cells. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def span (k : Nat) := 2^(95+16*k)

theorem positive (k : Nat) : 0<span k := Nat.two_pow_pos _

variable {x : Row} {a b : Bool} {k : Nat} {v : Data}

theorem cycle (h : incoming x a b k v) : Cycle x (front k-3) (span k) := by
  have r : Shared 7 x blanks := by
    intro i g
    exact (h.2 i (by unfold front;omega)).trans (Logic.blank _ _ _ (Or.inr (by omega)))
  rw [show front k-3=7-↑(95+16*k:Nat) by unfold front;omega]
  exact extendBlank r _

theorem periodic (h : incoming x a b k v) (n : Nat) :
    Track (read x (span k*n+scan k) (front k)) (Logic.q a b) v := by
  apply transfer _ (receive h)
  intro t i _
  rw [read,read,Nat.add_assoc]
  exact ((cycle h).times n).later _ _ (by omega)

theorem restores (h : incoming x a b k v) (n t : Nat) :
    Shared (front k-3) (right x (span k*n+t)) (right x t) :=
  ((cycle h).times n).later t

end Rule30.WriteChain.Select.Mailbox
