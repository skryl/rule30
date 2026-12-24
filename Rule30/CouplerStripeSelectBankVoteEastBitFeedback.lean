import Rule30.CouplerStripeSelectBankVoteEastBitRound

/-! On the high input, the CNOT's result is literally
the next key. It survives the receiver and reaches the next
CNOT operand on the same moving line without a change of sign. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Feedback (x : Row) (n : Nat) : Prop where
  source : Wire x (start true n) (!key x true n)
  receiver : right x (ask true n) (-18)=Rise.second x (start true n) 8 true
  restored : ask true n=before true (n+1)
  nextKey : key x true (n+1)=Rise.second x (start true n) 8 true
  carry : Unmasked x (ask true n) (start true (n+1)+12)
  operand : right x (start true (n+1)+12) (-18)=Rise.second x (start true n) 8 true
  next : Wire x (start true (n+1)) (!Rise.second x (start true n) 8 true)

theorem carry {x : Row} {s t : Nat} (l : s<t)
    (v : right x s (-18)=right x t (-18)) : Unmasked x s t := by
  refine ⟨l,?_⟩
  intro y g
  have f := Switch.Register.flip (i:=-18) (x:=y) (y:=right x s)
    (fun _ e => g _ (by omega)) (t-s)
  rw [←Switch.Register.add,show s+(t-s)=t by omega,v,Bool.xor_left_inj] at f
  exact f

theorem feedback {x : Row} (h : State x true) (n : Nat) : Feedback x n := by
  have a : Wire x (start true n) (true ^^ key x true n) := wire (active h n)
  rw [Bool.true_xor] at a
  have e : ask true n=before true (n+1) := by
    rw [ask,before,before,Nat.mul_succ]
    rfl
  have u : key x true (n+1)=Rise.second x (start true n) 8 true :=
    (transition h n).1.trans a.xor.symm
  have g : right x (ask true n) (-18)=Rise.second x (start true n) 8 true := by
    rw [e]
    exact u
  have p : Wire x (start true (n+1)) (true ^^ key x true (n+1)) := wire (active h _)
  rw [u,Bool.true_xor] at p
  have q := p.other
  rw [Bool.not_not] at q
  exact ⟨a,g,e,u,carry (by rw [e,start];omega) (g.trans q.symm),q,p⟩

theorem stateBit {x : Row} (h : State x true) (n : Nat) :
    right x (ask true n+1) (-19)=(x (-19) ^^ x (-18)) := savedBit h n

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
