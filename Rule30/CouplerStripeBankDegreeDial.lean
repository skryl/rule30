import Rule30.CouplerStripeBankDegreeFold

/-! Toggling the last assigned bit exchanges the two halves of the phase table. This identity does not depend on an order of enumeration. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def atWord (x : Row) (s n : Nat) (w : Word) := s+4*dial x s w n

theorem next (x : Row) (s n : Nat) (w : Word) (q : Bool) :
    let u := atWord x s n w
    atWord x s (n+1) (slot w n q)=
      if Carrier.sample x u (rank x n)=q then u else u+span n := by
  have g : dial x s (slot w n q) n=dial x s w n :=
    dependsOn _ _ _ _ _ (fun j l => if_pos l)
  dsimp only
  rw [atWord,atWord,dial,g,slot,if_neg (Nat.lt_irrefl n)]
  split
  · rfl
  rw [Nat.mul_add,←Nat.add_assoc]
  rfl

theorem split (x : Row) (s n : Nat) (w : Word) (f : Nat → Bool) :
    (f (atWord x s (n+1) (slot w n false)) ^^ f (atWord x s (n+1) (slot w n true)))=
    (f (atWord x s n w) ^^ f (atWord x s n w+span n)) := by
  rw [next,next]
  cases Carrier.sample x (atWord x s n w) (rank x n)
  · simp
  simp [Bool.xor_comm]

theorem linear (n : Nat) (f g : Table) :
    parity n (fun w => f w ^^ g w)=(parity n f ^^ parity n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,parity,←ih]
    congr 1
    funext w
    exact (show ∀a b c d : Bool,((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) by decide)
      _ _ _ _

theorem halves (x : Row) (s n : Nat) (f : Nat → Bool) :
    parity (n+1) (fun w => f (atWord x s (n+1) w))=
      (parity n (fun w => f (atWord x s n w)) ^^
        parity n (fun w => f (atWord x s n w+span n))) := by
  rw [parity,←linear]
  congr 1
  funext w
  exact split _ _ _ _ _

theorem telescope (x : Row) (s n : Nat) (f : Nat → Bool) :
    parity n (fun w => f (atWord x s n w) ^^ f (atWord x s n w+4))=
      (f s ^^ f (s+span n)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h := halves x s n (fun i => f i ^^ f (i+4))
    rw [h,ih]
    have e := ih (fun i => f (i+span n))
    simp only [show ∀a : Nat,a+4+span n=a+span n+4 from fun _ => by omega] at e
    rw [e,show s+span n+span n=s+span (n+1) by rw [double];omega]
    exact (show ∀a b c : Bool,((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

end Rule30.WriteChain.Bank.Degree
