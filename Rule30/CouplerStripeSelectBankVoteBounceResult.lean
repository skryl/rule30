import Rule30.CouplerStripeSelectBankVoteBounceExact
import Rule30.CouplerStripeSelectBankVoteBounceSharp
import Rule30.CouplerStripeSelectBankVoteBounceCone

/-! A passive shuttle suffices to deliver the same
path and truth tables with at most two simultaneous flags.
No fixed limit is imposed on the distances to the moving heads. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Passage (x : Row) (m k : Nat) (a : Bool) (j : Nat) (b : Bool) : Prop where
  source : Report x (Rise.pulse m) k a (Rise.first x (Rise.pulse m) k a)
    (Rise.second x (Rise.pulse m) k a)
  contact : Next x (Rise.pulse m+k) k a (Rise.pulse (m+1))
  ride : Track.Trip x (Rise.pulse (m+1)) k j b
  receiver : Report x (Rise.pulse (m+1)) j b (Rise.first x (Rise.pulse (m+1)) j b)
    (Rise.second x (Rise.pulse (m+1)) j b)
  changes : let t := Rise.pulse (m+1)+k
    Track.moving x t (Track.post k a t) a ↔ k<j
  nearby : let t := Rise.pulse (m+1)+k
    Track.adjacent x t (Track.post k a t) a ↔ j=k+1

variable {x : Row} {m k n j : Nat} {a b : Bool}

theorem passage (h : Rise.At m k a) (f : Rise.Patch x k n)
    (g : Flow.Link x (Rise.pulse (m+1)) j true b) :
    Passage x m k a j b := by
  have v := Track.passage h f g
  exact ⟨⟨follow h f,v.source.2⟩,contactAt h f,v.ride,
    ⟨move h f (follow h f) g,v.receiver.2⟩,v.changes,v.nearby⟩

theorem path (m : Nat) :
    ∃k a j b,Rise.At m k a ∧ Rise.At (m+1) j b ∧ Rise.Step m k a j b ∧
      Passage (Depth.base true) m k a j b := by
  obtain ⟨k,a,h⟩ := Rise.existsAt m
  obtain ⟨j,b,g⟩ := Rise.existsAt (m+1)
  exact ⟨k,a,j,b,h,g,Rise.step h g,passage h (Rise.original k 0) (Rise.lifted g (Rise.original j 0))⟩

theorem trials (r : Nat) :
    ∃m k a p q,r<k ∧ Rise.At m k a ∧ Rise.Supports m k a p q ∧
      ∀v w z : Bool,∃x j b,Rise.Case x m k a p q v w z j b ∧ Passage x m k a j b ∧
        (let t := Rise.pulse (m+1)+k
         Track.adjacent x t (Track.post k a t) a ↔ Rise.combine v w p q=true) := by
  obtain ⟨m,k,a,j,b,u,h,g,l⟩ := Rise.large r
  obtain ⟨p,q,y⟩ := Rise.advancing h g l
  refine ⟨m,k,a,p,q,u,h,y,?_⟩
  intro v w z
  obtain ⟨x,j',b',c⟩ := Rise.truth y v w z
  have d := Track.actual c.branch
  dsimp only at d ⊢
  rw [Rise.signal,c.firstOutput,c.secondOutput] at d
  exact ⟨x,j',b',c,passage h c.patch c.branch.next,d⟩

end Rule30.WriteChain.Select.Bank.Vote.Bounce
