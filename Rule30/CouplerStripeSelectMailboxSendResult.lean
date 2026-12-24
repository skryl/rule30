import Rule30.CouplerStripeSelectMailboxSendLaunch

/-! A finite preparation gives early copies, a delayed write into a chosen rank and recurring use of the nonlinear gate by every subsequent rank. -/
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

open Bank.Cascade (index)
attribute [local irreducible] Carrier.ray build index

/-- The bit changed at the tap and its thirteen simultaneous copies. -/
theorem together (m n : Nat) (w : Word) (c a b : Bool) (l : 59≤m) :
    let x := build m n w c a b
    let s := whenAt m
    let q := Logic.q a b
    (∀i,i<n → ray x s (tap i)=w i) ∧ ray x s (tap n)=(c ^^ q) ∧
      ray x s (↑(tap n)+1)=true ∧
      ∀i : Fin 13,
        let j := offset n+↑(Logic.port i.val)
        ray x (s-1) j=true ∧ ray x s j=q := by
  have h := meeting m n w c a b
  refine ⟨h.1,h.2.1,h.2.2,fun i => ?_⟩
  have e : 3384+4*(2*(slot m-416))+1=whenAt m := by
    unfold whenAt date scan slot;omega
  have g := priorCopies m n w c a b (2*(slot m-416)) i (by omega)
  dsimp only at g ⊢
  rw [e,show 3384+4*(2*(slot m-416))=whenAt m-1 by omega,Logic.value,
    show 2*(slot m-416)%2=0 by omega,decide_eq_true rfl,Bool.xor_true,Bool.not_not] at g
  exact g

/-- Local feedback and a nonlinear first-return operation on the very same orbit. -/
theorem continuing (m n : Nat) (w : Word) (c : Bool) (i bound : Nat) (r : n<i) :
    let f := build m n w c
    let s := whenAt m
    ∃u e,bound≤u ∧ u<start f s i bound+Bank.interval i ∧ ∀a b,
      let x := f a b
      Bank.Response.Operation x s i u (Logic.q a b ^^ e) ∧
      ∀v,index x s v+10≤index x s (v+1) ∧ Bank.Latch.Register x s v := by
  obtain ⟨u,e,l,d,j⟩ := command m n w c i bound r
  refine ⟨u,e,l,d,fun a b => ⟨j a b,fun v => ?_⟩⟩
  have h := loaded m n w c a b
  exact ⟨by unfold index;exact Quartet.spaced h v,Bank.Latch.register ⟨_,_,_,h⟩ v⟩

end Send

end Rule30.WriteChain.Select.Mailbox
