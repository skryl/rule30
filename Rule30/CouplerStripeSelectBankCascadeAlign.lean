import Rule30.CouplerStripeSelectBankCascadeReceive

/-! For the first two contacts the generic path takes
exactly the already verified variable returns, including when two
arrivals share their next departure. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray first leave index

variable {x : Row} {s t : Nat} {a b c : Bool}

theorem board (h : Loaded x s) : Relay.Board x s := by
  obtain ⟨_,_,k⟩ := h
  exact Relay.third k

theorem agree (h : Loaded x s) (r : Relay.Route x t a b c) :
    leave x s t 0=t+1 ∧ arrive x s t 0=t+44 ∧
      leave x s t 1=t+Relay.first a ∧ arrive x s t 1=t+Relay.receive a ∧
      leave x s t 2=t+Relay.second a b := by
  obtain ⟨i,j,k⟩ := coordinates h
  have u := launch h t
  rw [i] at u
  have y : leave x s t 0=t+1 :=
    unique u ⟨Nat.lt_succ_self _,stamp r.early.start,fun _ l _ => l⟩
  have z : arrive x s t 0=t+44 := by
    rw [arrive,y,flight,show 0+1=1 by rfl,i,j,show length 30 118=41 by rfl]
  have v := after h t 0
  rw [show 0+1=1 by rfl,z,j] at v
  have w : leave x s t 1=t+Relay.first a := unique v (emits r.middle)
  have f : arrive x s t 1=t+Relay.receive a := by
    rw [arrive,w,flight,show 1+1=2 by rfl,j,k,show length 118 214124=107000 by rfl,
      Relay.receive]
    omega
  have d := after h t 1
  rw [show 1+1=2 by rfl,f,k] at d
  exact ⟨y,z,w,f,unique d (emits r.final)⟩

theorem read (h : Loaded x s) (r : Relay.Route x t a b c) :
    command x s t 0=a ∧ command x s t 1=Relay.carry a b ∧
      command x s t 2=Relay.answer a b c := by
  obtain ⟨u,_,v,_,w⟩ := agree h r
  obtain ⟨i,j,k⟩ := coordinates h
  rw [command,command,command,u,v,w,i,j,k]
  exact ⟨r.early.start.1.1,r.middle.2.1.1.1,r.final.2.1.1.1⟩

theorem cleanFlights (h : Loaded x s) (r : Relay.Route x t a b c) :
    bias x s t 0=false ∧ bias x s t 1=false := by
  obtain ⟨u,_,v,_,_⟩ := agree h r
  obtain ⟨i,j,k⟩ := coordinates h
  rw [bias,bias,port,port,flight,flight,u,v,show 0+1=1 by rfl,show 1+1=2 by rfl,i,j,k]
  exact ⟨r.early.pulse,r.late.pulse⟩

end Rule30.WriteChain.Select.Bank.Cascade
