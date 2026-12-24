import Rule30.CouplerStripeSelectBankVoteFlowTick

/-! An arbitrary number of waiting inversions cancel from the
CNOT. The previous source also determines whether the next target
will transfer immediately or wait. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def mask (x : Row) (i : Int) (t d : Nat) := Depth.odd d ^^ right x (t+d) (i+2)

structure Transfer (x : Row) (i : Int) (t d : Nat) : Prop extends First x i t d where
  copied : right x (endAt t d) (i-1)=(right x t (i-1) ^^ right x t i)
  guard : right x (endAt t d) i=(right x t i ^^ mask x i t d)
  delayed : ∀u : Nat,u≤d →
    right x (t+u) (i-1)=Depth.bit (right x t (i-1)) u ∧
    right x (t+u) i=Depth.bit (right x t i) u

variable {x : Row} {i : Int} {t d v : Nat}

theorem transfer (h : First x i t d) : Transfer x i t d := by
  obtain ⟨b,c⟩ := low h.openAt
  obtain ⟨u,w⟩ := delay h.waiting (Nat.le_refl _)
  refine ⟨h,?_,?_,fun _ l => delay h.waiting l⟩
  · rw [endAt,b,u,w,Depth.bit,Depth.bit]
    exact (show ∀p q r : Bool,((p ^^ r) ^^ (q ^^ r))=(p ^^ q) by decide) _ _ _
  rw [endAt,c,w,Depth.bit,mask,Bool.xor_assoc]

theorem branch (h : Transfer x i t d) (g : First x (i-1) (endAt t d) v) :
    v=0 ↔ right x t i=mask x i t d := by
  rw [immediate g,Int.sub_add_cancel,h.guard]
  exact (show ∀b c : Bool,(b ^^ c)=false ↔ b=c by decide) _ _

theorem following (h : Transfer x i t d) (g : Transfer x (i-1) (endAt t d) v) :
    right x (endAt (endAt t d) v) (i-1-1)=
      (right x (endAt t d) (i-1-1) ^^ (right x t (i-1) ^^ right x t i)) := by
  rw [g.copied,h.copied]

end Rule30.WriteChain.Select.Bank.Vote.Flow
