import Rule30.CouplerStripeSelectBankVotePacked

/-! All eight intermediate packets share a two-input
feedback law. Starting with the two outputs and a single check
bit, the remaining eastern suffix depends only on the fixed
control. Both inputs arrive simultaneously at the next handoff. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

def packet (a b r : Bool) : Nat :=
  (if r then 0x52c7fa40 else 0x52d68f18) +
    a.toNat + 2*(b ^^ r).toNat + 4*b.toNat

def Holds (x : Row) (a b r : Bool) :=
  ∀i : Nat,x (↑i+1)=(packet a b r).testBit i

def Ports (x : Row) (a b r : Bool) :=
  ∀i : Nat,x (↑i+1)=(word true a b r).testBit (i+1)

theorem bits (a b r : Bool) :
    (packet a b r).testBit 0=a ∧ (packet a b r).testBit 1=(b ^^ r) ∧
    (packet a b r).testBit 2=b ∧ (packet a b r).testBit 20=(!r) := by
  decide +revert +kernel

theorem sent (z p q r : Bool) :
    Select.evolve (word z p q r) 15 >>> 1=packet (high p q r) (low q r) r := by
  decide +revert +kernel

theorem leading (z p q r : Bool) :
    word z p q r >>> 1=word true p q r >>> 1 := by decide +revert +kernel

variable {x y : Row} {z p q r a b : Bool}

theorem received (h : Loaded x z p q r) :
    Holds (right x 15) (high p q r) (low q r) r := by
  intro i
  rw [show (↑i:Int)+1=↑(i+1:Nat) by omega,read h,←sent z,Nat.testBit_shiftRight]
  rw [Nat.add_comm i 1]

theorem ports (h : Loaded x z p q r) : Ports x p q r := by
  intro i
  have e := congrArg (fun w : Nat => w.testBit i) (leading z p q r)
  simp only [Nat.testBit_shiftRight,Nat.add_comm 1 i] at e
  rw [show (↑i:Int)+1=↑(i+1:Nat) by omega,h]
  exact e

theorem common (h : Holds x a b r) (g : Holds y a b r) : Shared 1 x y := by
  intro i l
  rw [show i=↑(i-1).toNat+1 by omega,h,g]

theorem feedback (h : Holds x a b r) : Ports (right x 2033) a b r := by
  let q := b ^^ r
  let p := a ^^ !(q && r)
  have c : high p q r=a := by rw [high,show p=(a ^^ !(q && r)) from rfl,
    Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have d : low q r=b := by rw [low,show q=(b ^^ r) from rfl,
    Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have e := received (launch p q r)
  have f := ports (returnAt (launch p q r))
  rw [c,d] at e f
  intro i
  rw [(common h e).after 2033 _ (by omega),←Switch.Register.add]
  exact f i

end Rule30.WriteChain.Select.Bank.Vote
