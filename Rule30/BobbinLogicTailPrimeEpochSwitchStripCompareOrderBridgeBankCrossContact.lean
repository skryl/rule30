import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossSchedule

/-! A common causal transfer across four actual initializations.
The receiver sees the same correction for both launch values and
both old target values. Subsequent visits alternate the old bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
open Carrier (ray)
open Trio (bit)

def old (x : Row) (t i j : Nat) (w : Nat → Bool) (k : Nat) :=
  bit x (tap j) (depart t i j w k+delay i j)

variable {x : Row} {t i j : Nat} {w : Nat → Bool} {b r : Bool}

theorem high (a : input x t i j w b r) (k : Nat) :
    old x t i j w k=(r ^^ Projection.correction t j (set w i b)
      (first t i j w+span j*k+delay i j)) := by
  rw [old,depart,Nat.add_assoc]
  exact Projection.top a _

theorem receive (a : input x t i j w b r) (g : compatible i j) (k : Nat) :
    Rail.Contact x (tap i) (tap j) (depart t i j w k) (delay i j)
      (b ^^ adjustment t i j w) (old x t i j w k) (mask t i j w) := by
  have c : source x (depart t i j w k+delay i j) (tap j)=
      ((b ^^ adjustment t i j w) ^^ mask t i j w) := by
    rw [writeControl a g.1,mask,Bool.xor_assoc,←Bool.xor_assoc (adjustment t i j w),
      Bool.xor_self,Bool.false_xor]
  have y : ray x (depart t i j w k+delay i j) (↑(tap j)-1)=false := by
    rw [depart,Nat.add_assoc]
    exact below a _
  have f : bit x (tap j) (depart t i j w k+delay i j)=old x t i j w k := rfl
  have z := live a g.1 k
  obtain ⟨e,h⟩ := Rail.transfer (space g) z y f c
  refine ⟨⟨z,f,c⟩,y,e,?_,h⟩
  rw [bit,Carrier.advance,y,localRule,Bool.false_or,Bool.xor_comm,←c]
  rfl

theorem next (a : input x t i j w b r) (k : Nat) :
    old x t i j w (k+1)=(!old x t i j w k) := by
  have h := flips a (first t i j w+span j*k+delay i j)
  rw [old,old,depart,depart,Nat.mul_succ,show
    t+(first t i j w+(span j*k+span j))+delay i j=
    t+(first t i j w+span j*k+delay i j+span j) by omega,
    show t+(first t i j w+span j*k)+delay i j=t+(first t i j w+span j*k+delay i j) by omega]
  exact h

def family (f : Bool → Bool → Row) (t i j : Nat) (w : Nat → Bool) :=
  ∀b r : Bool,input (f b r) t i j w b r

def all (f : Bool → Bool → Row) (t i j : Nat) (w : Nat → Bool) (k : Nat) :=
  ∀q z : Bool,∃b r : Bool,
    Rail.Contact (f b r) (tap i) (tap j) (depart t i j w k) (delay i j)
      q z (mask t i j w)

theorem common {f : Bool → Bool → Row} (h : family f t i j w) (g : compatible i j)
    (k : Nat) : all f t i j w k := by
  intro q z
  let b := q ^^ adjustment t i j w
  let r := z ^^ Projection.correction t j (set w i b) (first t i j w+span j*k+delay i j)
  have a := receive (h b r) g k
  have c : (b ^^ adjustment t i j w)=q := by
    unfold b;rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have e : old (f b r) t i j w k=z := by
    rw [high (h b r)]
    unfold r;rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rw [c,e] at a
  exact ⟨b,r,a⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
