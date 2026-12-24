import Rule30.CouplerStripeSelectBankVoteRoute

/-! Changing one data cell at the intermediate handoff
while keeping its strict eastern suffix fixed changes the same
data cell at the next input. This is an independent causal test. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

def Direct (x : Row) (i : Int) :=
  ∀y : Row,Shared (i+1) y x → right y 2033 i=y i

variable {x : Row} {p q r : Bool}

theorem values (h : Holds x p q r) : x 1=p ∧ x 2=(q ^^ r) ∧ x 3=q := by
  obtain ⟨a,b,c,_⟩ := bits p q r
  exact ⟨(h 0).trans a,(h 1).trans b,(h 2).trans c⟩

theorem controls (h : Ports x p q r) : x 1=p ∧ x 3=q ∧ x 21=r := by
  have e : ∀a b c : Bool,(word true a b c).testBit 1=a ∧
      (word true a b c).testBit 3=b ∧ (word true a b c).testBit 21=c :=
    by decide +kernel
  obtain ⟨a,b,c⟩ := e p q r
  exact ⟨(h 0).trans a,(h 2).trans b,(h 20).trans c⟩

theorem path {i : Int} (e : right x 2033 i=x i) : Direct x i := by
  intro y g
  have f := Switch.Register.flip g 2033
  rw [e] at f
  exact Bool.xor_left_inj.mp f

theorem linked (h : Holds x p q r) :
    right x 2033 1=x 1 ∧ right x 2033 3=x 3 ∧ Direct x 1 ∧ Direct x 3 := by
  obtain ⟨a,_,b⟩ := values h
  obtain ⟨g,k,_⟩ := controls (feedback h)
  exact ⟨g.trans a.symm,k.trans b.symm,path (g.trans a.symm),path (k.trans b.symm)⟩

theorem two (p q r : Bool) :
    ∃y,Holds y p q r ∧ Ports (right y 2033) p q r := by
  let b := q ^^ r
  let a := p ^^ !(b && r)
  have m := received (launch a b r)
  have e : high a b r=p := by rw [high,show a=(p ^^ !(b && r)) from rfl,
    Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have f : low b r=q := by rw [low,show b=(q ^^ r) from rfl,
    Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rw [e,f] at m
  exact ⟨_,m,feedback m⟩

end Rule30.WriteChain.Select.Bank.Vote
