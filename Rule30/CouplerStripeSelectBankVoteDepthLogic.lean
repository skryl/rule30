import Rule30.CouplerStripeSelectBankVoteDepthStore

/-! The three-tick local calculation is independent of the
rest of the row. On an odd marker the preceding tick is already
a three-input controlled toggle. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

def guard (w p a f g : Bool) : Prop :=
  (p || f)=true ∨ (a=true ∧ p=false ∧ w=true ∧ f=false ∧ g=false)

def shape (u w p a f g : Bool) :=
  let v := a && w
  let z := !a
  let r := Rule30.localRule u v z
  let s := Rule30.localRule v z false
  let b := Rule30.localRule z false p
  let c := Rule30.localRule false p f
  let d := Rule30.localRule p f g
  let y := Rule30.localRule r s b
  (y, Rule30.localRule y (Rule30.localRule s b c) (Rule30.localRule b c d))

theorem logic (u w p a f g : Bool) (h : guard w p a f g) :
    (a=true → (shape u w p a f g).1=(u ^^ (p && !w))) ∧
    (shape u w p a f g).2=(u ^^ p ^^ a) := by
  unfold guard at h
  decide +revert +kernel

theorem readout (x : Row) (k : Nat) (u w p a f g : Bool)
    (i : ray x k (-1)=u) (j : ray x k 0=(a && w)) (e : ray x k 1=(!a))
    (l : ray x k 2=false) (m : ray x k 3=p) (n : ray x k 4=f) (s : ray x k 5=g) :
    (ray x (k+2) 3,ray x (k+3) 5)=shape u w p a f g := by
  rw [step5 x (k+2),step3 x (k+1),step4 x (k+1),step5 x (k+1),
    step1 x k,step2 x k,step3 x k,step4 x k,step5 x k,i,j,e,l,m,n,s]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.Depth
