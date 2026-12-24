import Rule30.CouplerStripeSelectMailboxSend

/-! Choose every seventh slot. The result and the high neighbor arrive together on the required carrier phase. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Strip.Head.Train.Compare.Order (shift)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap installed displacement)
open Rule30.WriteChain.Bank.Degree (Word)

namespace Send

def slot (m : Nat) := 6+7*m
def whenAt (m : Nat) := date (slot m)

def pipe (m : Nat) (c : Bool) : Channel :=
  ⟨whenAt m,gap (slot m),line (src (slot m) c false false) (gap (slot m)),
    by unfold whenAt date scan slot;omega⟩

theorem arrives (m : Nat) (c a b : Bool) :
    (pipe m c).receives (src (slot m) c a b) (c ^^ Logic.q a b) := by
  refine ⟨fun t l => before _ _ l _ _ _,?_⟩
  obtain ⟨_,_,_,_,_,r,p,_⟩ := receive (launch a b (single (slot m) c))
  simp only [read,result,show front (slot m)-3+↑(3:Nat)=front (slot m) by omega,
    show front (slot m)-3+↑(4:Nat)=front (slot m)+1 by omega] at r p
  change line _ (gap (slot m)) (whenAt m)=_
  rw [pair]
  exact Prod.ext r p

def build (m n : Nat) (w : Word) (c a b : Bool) :=
  Strip.Head.Train.Compare.Order.Bridge.Bank.row (pipe m c) (src (slot m) c a b) n w

theorem loaded (m n : Nat) (w : Word) (c a b : Bool) :
    installed (build m n w c a b) (whenAt m) n w (c ^^ Logic.q a b) :=
  Strip.Head.Train.Compare.Order.Bridge.Bank.load (arrives m c a b) n w

theorem meeting (m n : Nat) (w : Word) (c a b : Bool) :
    let y := ray (build m n w c a b) (whenAt m)
    (∀i,i<n → y (tap i)=w i) ∧ y (tap n)=(c ^^ Logic.q a b) ∧
      y (↑(tap n)+1)=true := by
  have h := loaded m n w c a b
  exact ⟨Strip.Head.Train.Compare.Order.Bridge.Bank.lower h,h.2⟩

end Send

end Rule30.WriteChain.Select.Mailbox
