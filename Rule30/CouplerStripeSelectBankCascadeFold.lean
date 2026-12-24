import Rule30.CouplerStripeSelectBankCascadeWords

/-! The moment chosen for a lower word does not depend on
its extension. Pairing sibling words telescopes the XOR of all
successive changes down to the end points. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word Table parity linear)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)

theorem dependsOn (x : Row) (s t n : Nat) (w v : Word)
    (e : ∀i,i<n → w i=v i) : pick x s t w n=pick x s t v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pick,pick,ih (fun i b => e i (by omega)),e n (by omega)]

theorem next (x : Row) (s t n : Nat) (w : Word) (q : Bool) :
    let u := pick x s t w n
    pick x s t (slot w n q) (n+1)=
      if issued x s u n=q then u else u+interval n := by
  have g : pick x s t (slot w n q) n=pick x s t w n :=
    dependsOn _ _ _ _ _ _ (fun j l => if_pos l)
  dsimp only
  rw [pick,g,slot,if_neg (Nat.lt_irrefl n)]

theorem siblings (x : Row) (s t n : Nat) (w : Word) (f : Nat → Bool) :
    (f (pick x s t (slot w n false) (n+1)) ^^ f (pick x s t (slot w n true) (n+1)))=
    (f (pick x s t w n) ^^ f (pick x s t w n+interval n)) := by
  rw [next,next]
  cases issued x s (pick x s t w n) n
  · simp
  simp [Bool.xor_comm]

theorem halves (x : Row) (s t n : Nat) (f : Nat → Bool) :
    parity (n+1) (fun w => f (pick x s t w (n+1)))=
      (parity n (fun w => f (pick x s t w n)) ^^
        parity n (fun w => f (pick x s t w n+interval n))) := by
  rw [parity,←linear]
  congr 1
  funext w
  exact siblings _ _ _ _ _ _

theorem telescope (x : Row) (s t n : Nat) (f : Nat → Bool) :
    parity n (fun w => f (pick x s t w n) ^^ f (pick x s t w n+4))=
      (f t ^^ f (t+interval n)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h := halves x s t n (fun i => f i ^^ f (i+4))
    rw [h,ih]
    have e := ih (fun i => f (i+interval n))
    simp only [show ∀a : Nat,a+4+interval n=a+interval n+4 from fun _ => by omega] at e
    rw [e,show t+interval n+interval n=t+interval (n+1) by rw [double];omega]
    exact (show ∀a b c : Bool,((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

end Rule30.WriteChain.Select.Bank.Cascade
