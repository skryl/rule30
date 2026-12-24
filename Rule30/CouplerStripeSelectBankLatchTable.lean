import Rule30.CouplerStripeSelectBankLatchWord

/-! The order of the assignment sweep does not change
total parity. This connects the simultaneous latch words directly
to the existing temporal parity argument. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word parity linear tab)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)
open Cascade (index settledAt)
attribute [local irreducible] Carrier.ray index

theorem dependsOn (x : Row) (s t n : Nat) (w v : Word)
    (e : ∀i,i<n → w i=v i) : pick x s t w n=pick x s t v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pick,pick,ih (fun i b => e i (by omega)),e n (by omega)]

theorem slotTime (x : Row) (s t n : Nat) (w : Word) (q : Bool) :
    let u := pick x s t w n
    pick x s t (slot w n q) (n+1)=
      if stored x s u n=q then u else u+interval n := by
  have g : pick x s t (slot w n q) n=pick x s t w n :=
    dependsOn _ _ _ _ _ _ (fun j l => if_pos l)
  dsimp only
  rw [pick,g,slot,if_neg (Nat.lt_irrefl n)]

theorem enumeration (x : Row) (s t n : Nat) (f : Nat → Bool) :
    parity n (fun w => f (pick x s t w n))=tab x t n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold tab
    rw [Rule30.WriteChain.Bank.Degree.halves]
    change _=(tab x t n f ^^ tab x t n (fun u => f (u+interval n)))
    rw [←ih,←ih,parity,←linear]
    congr 1
    funext w
    rw [slotTime,slotTime]
    cases stored x s (pick x s t w n) n
    · simp
    simp [Bool.xor_comm]

end Rule30.WriteChain.Select.Bank.Latch
