import Rule30.CouplerStripeSelectBankDispatchTransition

/-! The common update table on all lower emitted commands
has odd truth-table parity for each rank. Sum the table for one
orbit of the lower bits and cancel the repeated interior terms. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word parity essential each prepare)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)
attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index key update

variable {x : Row} {s n i : Nat} {w : Word} {q : Bool}

theorem sum (h : installed x s n w q) (b : 2≤n) (a : i≤n) :
    parity i (update i)=true := by
  have y := loaded h b
  let t := Cascade.base x s i
  obtain ⟨l,_,p⟩ : Cascade.settledAt x s i≤t ∧ s+31≤t ∧ t%4=3 :=
    Cascade.started _ _ _
  have k : s+interval i≤t := by
    unfold Cascade.settledAt Cascade.wake Strip.Head.Train.Compare.Order.Bridge.Bank.fromTime at l
    omega
  let f := fun u => Cascade.command x s (u+4) i
  have e : update i=(fun v => f (Cascade.pick x s t v i) ^^ f (Cascade.pick x s t v i+4)) := by
    funext v
    obtain ⟨c,_,d⟩ := Cascade.bound x s t v i
    have r := nextWord h b a (t:=Cascade.pick x s t v i+4) (v:=v)
      (by omega) (by omega) (fun _ z => Cascade.chosen y l v z)
    unfold f
    rw [r,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  rw [e,Cascade.telescope]
  have j : f (t+interval i)=(!f t) := Cascade.complement y l
  rw [j]
  exact (show ∀r : Bool,(r ^^ !r)=true by decide) _

theorem odd (i : Nat) : parity i (update i)=true :=
  sum (Rule30.WriteChain.Bank.Degree.start (i+2) (fun _ => false)) (by omega) (by omega)

theorem uses (i j : Nat) (l : j<i) : essential i j (update i) :=
  each i _ (odd i) j l

end Rule30.WriteChain.Select.Bank.Dispatch
