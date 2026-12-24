import Rule30.CouplerStripeSelectBankVoteRiseBranch
import Rule30.CouplerStripeSelectBankVoteRiseTiming

/-! Two fixed input signs describe the nonlinear
address choice from the raw initial bits as well as from the
two computed outputs. The third bit can be varied independently. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {m k j : Nat} {a b p q v w z : Bool}

theorem literal (m k : Nat) : ∃u v,∀x n,Patch x k n →
    test x (pulse (m+1)) k=combine (x (Depth.slot k)) (x (Depth.slot k-1)) u v := by
  let t := pulse (m+1)
  obtain ⟨y,f,r,d⟩ := blank t k
  refine ⟨y (Depth.slot k),y (Depth.slot k-1),?_⟩
  intro x n g
  have h := agree g f
  have e : (x (Depth.slot k)=y (Depth.slot k) ∧ x (Depth.slot k-1)=y (Depth.slot k-1)) ↔
      (primary x t k=primary y t k ∧ secondary x t k=secondary y t k) := by
    have h1 := (transmitted h 0 0 false).symm.trans (transmitted h 0 t false)
    rw [primary,primary,secondary,secondary,Switch.Register.start,Switch.Register.start] at h1
    exact h1
  rw [r,d] at e
  exact (show ∀p q b c j m : Bool,
    ((p=b ∧ q=c) ↔ (j=false ∧ m=false)) → (j || m)=combine p q b c by decide)
      _ _ _ _ _ _ e

structure Case (x : Row) (m k : Nat) (a p q v w z : Bool) (j : Nat) (b : Bool) : Prop where
  patch : Patch x k 3
  branch : Branch x m k a p q j b
  firstOutput : first x (pulse m) k a=v
  secondOutput : second x (pulse m) k a=w
  third : target x (pulse (m+1)) k=z
  operation : target x (pulse (m+1)+1) k=(z ^^ combine v w p q)
  active : combine v w p q=true → j=k+1 ∧ first x (pulse (m+1)) j b=(!z)
  skipped : combine v w p q=false → k+1<j ∧ ((j=k+2 ∧ b=true) ↔ z=true)

theorem truth (h : Supports m k a p q) (v w z : Bool) :
    ∃x j b,Case x m k a p q v w z j b := by
  obtain ⟨x,f,r,d,u⟩ := trial (pulse m) (pulse (m+1)) k a v w z
  obtain ⟨j,b,c⟩ := h _ _ f
  have s := c.selects
  have e := c.operation
  rw [signal,r,d] at s e
  rw [u] at e
  refine ⟨x,j,b,f,c,r,d,u,e,?_,?_⟩
  · intro y
    have l := s.mpr y
    rw [y,Bool.xor_true] at e
    exact ⟨l,(c.delivers l).trans e⟩
  intro y
  have g : j≠k+1 := fun l => Bool.noConfusion (y.symm.trans (s.mp l))
  have l : k+1<j := by have := c.moves;omega
  have t := oneMore c.next.scan.address l
  rw [u] at t
  exact ⟨l,t⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise
