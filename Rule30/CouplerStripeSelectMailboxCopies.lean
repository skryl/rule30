import Rule30.CouplerStripeSelectMailboxResult

/-! As a record changes the gate, all thirteen distant receivers can write the original result at that very tick. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {a b : Bool} {w : Tape} {k : Nat} {v : Data}

theorem ahead (g : first w k v) (a b : Bool) (t : Nat) (j : Int)
    (l : front k+2*↑t<j) :
    ray (row a b w) t j=ray (Logic.seed a b) t j :=
  Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.ahead (launch a b g).2 t j l

theorem waiting (g : first w k v) (a b : Bool) (n : Nat) (h : n≤k+2) :
    ray (row a b w) (33+8*n) 29=Logic.q a b := by
  rw [ahead g _ _ _ _ (by unfold front;omega),Logic.output]

theorem previous (g : first w k v) (a b : Bool) (m : Nat)
    (l : 3384+4*m<date k) (i : Fin 13) :
    ray (row a b w) (3384+4*m) (Logic.port i.val)=true ∧
    ray (row a b w) (3384+4*m+1) (Logic.port i.val)=(!Logic.value (Logic.q a b) m) := by
  have h := Logic.limits i
  unfold date scan at l
  rw [ahead g _ _ _ _ (by unfold front;omega),ahead g _ _ _ _ (by unfold front;omega)]
  exact (Logic.distributed a b m i).2.2.2

theorem joint (g : first w k v) (a b : Bool) (l : 416≤k) :
    let x := row a b w
    ray x (date k) 29=(v.c ^^ Logic.q a b) ∧
    ∀i : Fin 13,ray x (date k-1) (Logic.port i.val)=true ∧
      ray x (date k) (Logic.port i.val)=Logic.q a b := by
  have t := (actions a b g 0).1
  rw [Nat.mul_zero,Nat.zero_add,Switch.Register.west,
    show front k+2*↑(date k)=29 by unfold front date scan;omega] at t
  refine ⟨t,?_⟩
  intro i
  have r := previous g a b (2*(k-416)) (by unfold date scan;omega) i
  rw [show 3384+4*(2*(k-416))+1=date k by unfold date scan;omega,
    show 3384+4*(2*(k-416))=date k-1 by unfold date scan;omega,Logic.value,
    show 2*(k-416)%2=0 by omega,decide_eq_true rfl,Bool.xor_true,Bool.not_not] at r
  exact r

end Rule30.WriteChain.Select.Mailbox
