import Rule30.CouplerStripeSelectBankDispatchAssign

/-! With the lower word fixed, the event calculations use
only the load time modulo four. The derivation includes the variable
return dates and the resulting XOR corrections. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap follows phase access)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Projection (correction)
attribute [local irreducible] Carrier.ray

variable {s r i : Nat}

theorem equalDrive (p : s%4=r%4) (i : Nat) (w : Word) (u : Nat) :
    drive s i w u=drive r i w u := by
  have a := (Strip.Head.Train.Compare.Order.Bridge.Bank.Relay.congruent s i w).trans
    (p.trans (Strip.Head.Train.Compare.Order.Bridge.Bank.Relay.congruent r i w).symm)
  have b := Strip.Head.Train.Compare.Order.Bridge.Bank.Relay.same a
    (Strip.Head.Train.Compare.Order.Bridge.Bank.enough s i w)
    (Strip.Head.Train.Compare.Order.Bridge.Bank.enough r i w)
    (fun j l => (Strip.Head.Train.Compare.Order.Bridge.Bank.loaded s i w j l).trans
      (Strip.Head.Train.Compare.Order.Bridge.Bank.loaded r i w j l).symm)
  have c := b.after u
  rw [←Carrier.add,←Carrier.add] at c
  exact c _ (by omega)

theorem predictClock (p : s%4=r%4) (i : Nat) (w : Word) (u : Nat) :
    predict s i w u=predict r i w u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [predict,predict,ih,equalDrive p]

theorem seekClock (p : s%4=r%4) (i : Nat) (w : Word) (u k : Nat) :
    seek s i w u k=seek r i w u k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [seek,seek,predictClock p,ih]

theorem delayClock (p : s%4=r%4) (t : Nat) (w : Word) (i : Nat) :
    delay s t w i=delay r t w i := by
  induction i with
  | zero => exact seekClock p _ _ _ _
  | succ i ih => rw [delay,delay,ih,next,next,seekClock p]

theorem one (s i : Nat) (w : Word) (u : Nat) :
    correction s i w (u+1)=(drive s i w u ^^ correction s i w u) := by
  rw [correction,correction,←Nat.add_assoc,Carrier.advance,access,localRule,Bool.false_or]
  exact (show ∀a b c : Bool,(a ^^ (b ^^ c))=(b ^^ (a ^^ c)) by decide) _ _ _

theorem correctionClock (p : s%4=r%4) (i : Nat) (w : Word) (u : Nat) :
    correction s i w u=correction r i w u := by
  induction u with
  | zero => simp [correction]
  | succ u ih => rw [one,one,ih,equalDrive p]

theorem offsetClock (p : s%4=r%4) (t i : Nat) (w : Word) :
    adjustment s t i w=adjustment r t i w := by
  rw [adjustment,adjustment,delayClock p,correctionClock p]

end Rule30.WriteChain.Select.Bank.Dispatch
