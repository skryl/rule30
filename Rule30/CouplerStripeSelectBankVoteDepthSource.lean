import Rule30.CouplerStripeSelectBankVoteDepthHead

/-! Each selected launch has the preceding output on the high
pin, and the enabled physical vote uses it again at this launch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Cycle)
open Carrier (ray)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem ready (p : Bool) (n : Nat) :
    Loaded (epoch p n) true (bit p n) true true := by
  have h : ∀p a : Bool,headWord p a >>> 4=word true (p ^^ a) true true := by decide +kernel
  intro i
  have e := visit p n (4+i)
  rw [show (-4:Int)+↑(4+i:Nat)=↑i by omega] at e
  rw [bit,←h,Nat.testBit_shiftRight,e]

theorem near (p : Bool) (n : Nat) :
    epoch p n (-1)=false ∧ epoch p n (-2)=false ∧
    epoch p n (-3)=odd n ∧ epoch p n (-4)=(odd n && p) := by
  have h : ∀p a : Bool,(headWord p a).testBit 3=false ∧ (headWord p a).testBit 2=false ∧
      (headWord p a).testBit 1=a ∧ (headWord p a).testBit 0=(a && p) := by decide +kernel
  obtain ⟨b,c,d,e⟩ := h p (odd n)
  have u := visit p n
  exact ⟨(u 3).trans b,(u 2).trans c,(u 1).trans d,(u 0).trans e⟩

theorem resets (p : Bool) : Cycle (base p) (-4) 8192 := by
  intro i l
  have e := visit p 2 (i+4).toNat
  have u := first p (i+4).toNat
  rw [show (-4:Int)+↑(i+4).toNat=i by omega] at e u
  exact e.trans u.symm

theorem vote (p : Bool) (n : Nat) :
    Round (epoch p n) (bit p n) true true :=
  Vote.round ⟨true,ready p n,Or.inl rfl⟩

theorem previous (p : Bool) (n : Nat) :
    ray (stage (base p) (2*n+1)) 15 31=bit p (n+1) ∧
    ray (stage (base p) (2*n+1)) 15 33=true := by
  have e := (Vote.forever p true true (2*n+1)).2.2
  change stage (base p) (2*n+1+1) 1=_ ∧ stage (base p) (2*n+1+1) 3=_ at e
  have z : stage (base p) (2*n+1+1)=epoch p (n+1) := by
    rw [stage,epoch,show 2048*(2*n+1+1)=4096*(n+1) by omega]
  rw [z] at e
  obtain ⟨u,v,_⟩ := (vote p (n+1)).entry
  exact ⟨e.1.symm.trans u,e.2.symm.trans v⟩

end Rule30.WriteChain.Select.Bank.Vote.Depth
