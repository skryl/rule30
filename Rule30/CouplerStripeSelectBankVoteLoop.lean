import Rule30.CouplerStripeSelectBankVotePacked

/-! All future visits to the right-moving block.
An auxiliary cell may alternate when both lower pins are low.
It never spoils the command on a high branch. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

def Active (x : Row) (p q r : Bool) := ∃z,Loaded x z p q r ∧ valid z q r

def stage (x : Row) (k : Nat) := right x (2048*k)

variable {x : Row} {p q r z : Bool}

theorem pins (h : Loaded x z p q r) :
    x 1=p ∧ x 3=q ∧ x 21=r := by
  have e : ∀a b c d : Bool,(word a b c d).testBit 1=b ∧
      (word a b c d).testBit 3=c ∧ (word a b c d).testBit 21=d :=
    by decide +kernel
  obtain ⟨a,b,c⟩ := e z p q r
  exact ⟨(h 1).trans a,(h 3).trans b,(h 21).trans c⟩

theorem fixed (h : Loaded x z p q r) : Shared 4 (right x 2048) x := by
  have y := returnAt h
  intro i l
  have a : ∀u a b c v e f : Bool, (word u a b f >>> 4)=(word c v e f >>> 4) := by
    decide +kernel
  have f := congrArg (fun w : Nat => w.testBit (i-4).toNat)
    (a (west z q r) (high p q r) (low q r) z p q r)
  simp only [Nat.testBit_shiftRight] at f
  rw [show i=↑(4+(i-4).toNat:Nat) by omega,y,h]
  exact f

theorem active (p q r : Bool) : Active (seed p q r) p q r :=
  ⟨true,launch p q r,Or.inl rfl⟩

theorem nextStage (x : Row) (k : Nat) : stage x (k+1)=right (stage x k) 2048 := by
  rw [stage,stage,Nat.mul_succ,Switch.Register.add]

theorem next (h : Active x p q r) : Active (right x 2048) (high p q r) (low q r) r := by
  obtain ⟨z,b,v⟩ := h
  exact ⟨_,returnAt b,safe z q r v⟩

theorem visits (h : Active x p q r) (k : Nat) :
    Active (stage x k) (run p q r k).1 (run p q r k).2 r := by
  induction k with
  | zero =>
    rw [run,stage,Nat.mul_zero,Switch.Register.start]
    exact h
  | succ k ih => rw [nextStage,run]; exact next ih

end Rule30.WriteChain.Select.Bank.Vote
