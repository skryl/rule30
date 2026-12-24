import Rule30.CouplerStripeSelectBankVoteTranslate

/-! The commands use the ordinary physical 01 pair,
the two matching copies, the high neighbor and the next use.
The receiver holds its earlier value to the enabled decision. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Latch (state action)

structure Operation (x : Row) (p q r : Bool) : Prop where
  sender : Relay.Fire x 3 0 q
  first : Relay.Fire x 27 11 (!r)
  incoming : ray x 11 25=(!q) ∧ ray x 11 26=false ∧
    ray x 12 25=p ∧ ray x 12 26=false
  emitted : state x 27 10=r ∧ action x 27 10=(true,false)
  idle : state x 27 11=r ∧ action x 27 11=(false,false)
  ready : state x 27 12=r ∧ action x 27 12=(q,q && p)
  result : state x 27 13=choice p q r
  exact : flag x 27 13 ↔ q=true
  second : q=true → Relay.Fire x 27 13 (high p q r)
  output : ray x 15 31=high p q r ∧ ray x 15 33=low q r

attribute [local irreducible] Carrier.ray Switch.Register.right
variable {x : Row} {z p q r : Bool}

theorem fire {i t : Nat} (e : event (sample x) i t q) :
    Relay.Fire x i t q := by
  unfold event sample at e
  simp only [Int.natCast_add] at e
  obtain ⟨a,b,c,d,f,g,h⟩ := e
  refine ⟨⟨a,Prod.ext b c,Prod.ext d ?_⟩,⟨f,?_⟩,d,h⟩
  · change ray x (t+2) (↑i+4)=(true ^^ !q)
    exact f.trans ((show ∀b : Bool,b=(true ^^ !b) by decide) _)
  rw [show (↑i:Int)+4+1=↑i+5 by omega]
  exact g

theorem real (h : Loaded x z p q r) (v : valid z q r) : Operation x p q r := by
  obtain ⟨a,b,c,d,f,g,e,k,m,y,t,w,u,z⟩ := track h v
  have i (t : Nat) (b c d : Bool) (l : point (sample x) t=(b,c,d)) :
      state x 27 t=b ∧ action x 27 t=(c,d) :=
    ⟨congrArg Prod.fst l,congrArg Prod.snd l⟩
  refine ⟨fire a,fire b,⟨c,d,f,g⟩,i _ _ _ _ e,i _ _ _ _ k,i _ _ _ _ m,y,?_,
    fun r => fire (w r),u,z⟩
  change (sample x 14 30,sample x 14 31)=(false,true) ↔ q=true
  rw [Prod.mk.injEq]
  exact t

theorem polarity (p q r : Bool) (e : q=true) : high p q r=(!choice p q r) := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote
