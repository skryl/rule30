import Rule30.CouplerStripeSelectBankVoteTrackSpace

/-! The local contacts and rides select exactly the
linked sequence on one fixed seed. All eight initial input tests
at any advancing step are observed through the next answer. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Passage (x : Row) (m k : Nat) (a : Bool) (j : Nat) (b : Bool) : Prop where
  source : Report x (Rise.pulse m) k a (Rise.first x (Rise.pulse m) k a)
    (Rise.second x (Rise.pulse m) k a)
  contact : Next x (Rise.pulse m+k) k a (Rise.pulse (m+1))
  ride : Trip x (Rise.pulse (m+1)) k j b
  receiver : Report x (Rise.pulse (m+1)) j b (Rise.first x (Rise.pulse (m+1)) j b)
    (Rise.second x (Rise.pulse (m+1)) j b)
  changes : let t := Rise.pulse (m+1)+k
    moving x t (post k a t) a ↔ k<j
  nearby : let t := Rise.pulse (m+1)+k
    adjacent x t (post k a t) a ↔ j=k+1

variable {x : Row} {m k n j : Nat} {a b : Bool}

theorem passage (h : Rise.At m k a) (f : Rise.Patch x k n)
    (g : Flow.Link x (Rise.pulse (m+1)) j true b) :
    Passage x m k a j b := by
  have y := Rise.input h.1 f
  have r := contactAt h f
  have l := order y r g.scan
  have v := h.1
  have u : 0<k := by omega
  exact ⟨output h f,r,ride g.scan u l,
    ⟨move h f (output h f).1 g,capture y (atTime y _) (by omega) g⟩,
    direction u l g.scan,classifies u l g.scan⟩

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
         adjacent x t (post k a t) a ↔ Rise.combine v w p q=true) := by
  obtain ⟨m,k,a,j,b,u,h,g,l⟩ := Rise.large r
  obtain ⟨p,q,y⟩ := Rise.advancing h g l
  refine ⟨m,k,a,p,q,u,h,y,?_⟩
  intro v w z
  obtain ⟨x,j',b',c⟩ := Rise.truth y v w z
  have d := actual c.branch
  dsimp only at d ⊢
  rw [Rise.signal,c.firstOutput,c.secondOutput] at d
  exact ⟨x,j',b',c,passage h c.patch c.branch.next,d⟩

end Rule30.WriteChain.Select.Bank.Vote.Track
