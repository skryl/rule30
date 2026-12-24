import Rule30.CouplerStripeSelectBankDispatchRepeat

/-! Moving by a full cycle reproduces all earlier
commands and translates their dates by exactly the same amount. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)
attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index

variable {x : Row} {s t n i : Nat} {w : Word} {q : Bool}

theorem times (h : installed x s n w q) (b : 2≤n) (a : i≤n) (l : s+interval i≤t)
    (k : Nat) :
    Cascade.leave x s (t+interval (i+1)*k) i=Cascade.leave x s t i+interval (i+1)*k ∧
      Cascade.command x s (t+interval (i+1)*k) i=Cascade.command x s t i := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have y : interval (i+1)*(k+1)=interval (i+1)*k+interval i+interval i := by
      rw [Nat.mul_succ,Cascade.double,Nat.add_assoc]
    rw [y,←Nat.add_assoc,←Nat.add_assoc,shift h b a (by omega),shift h b a (by omega),
      opposite h b a (by omega),opposite h b a (by omega),Bool.not_not,ih.1,ih.2]
    exact ⟨by omega,rfl⟩

theorem whole (h : installed x s n w q) (b : 2≤n) (a : i≤n) (l : s+interval n≤t)
    (k : Nat) :
    Cascade.leave x s (t+interval (n+1)*k) i=Cascade.leave x s t i+interval (n+1)*k ∧
      Cascade.command x s (t+interval (n+1)*k) i=Cascade.command x s t i := by
  have m := before a
  have d : interval (i+1) ∣ interval (n+1) :=
    Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ a))
  obtain ⟨u,r⟩ := Nat.dvd_trans d (Nat.dvd_mul_right _ k)
  rw [r]
  exact times h b a (by omega) u

theorem persists (h : installed x s n w q) (b : 2≤n) (a : i≤n) (l : interval n≤t)
    (k : Nat) :
    Cascade.leave x s (s+t+interval (n+1)*k) i=s+delay s t w i+interval (n+1)*k ∧
      Cascade.command x s (s+t+interval (n+1)*k) i=Cascade.command x s (s+t) i := by
  have e := whole h b a (t:=s+t) (by omega) k
  rwa [timing h b l a] at e

end Rule30.WriteChain.Select.Bank.Dispatch
