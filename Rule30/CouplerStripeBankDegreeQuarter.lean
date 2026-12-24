import Rule30.CouplerStripeBankDegreeDelta

/-! At least one recurring phase in four is an odd single-tick decision, uniformly for all loaded words. It is selected independently of the input. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def selector (t i u : Nat) := parity i (delta t i u 1)

theorem steps (t i u : Nat) :
    ((selector t i u ^^ selector t i (u+1)) ^^
      (selector t i (u+2) ^^ selector t i (u+3)))=true := by
  unfold selector
  rw [←linear,←linear,←linear,←complete t i u]
  congr 1
  funext w
  unfold delta
  simp only [←Nat.add_assoc]
  exact (show ∀a b c d e : Bool,
    (((a ^^ b) ^^ (b ^^ c)) ^^ ((c ^^ d) ^^ (d ^^ e)))=(a ^^ e) by decide) _ _ _ _ _

theorem stable (t i u : Nat) : selector t i (u+4)=selector t i u := by
  have g := steps t i u
  have h := steps t i (u+1)
  exact (show ∀a b c d e : Bool,
    ((a ^^ b) ^^ (c ^^ d))=true → ((b ^^ c) ^^ (d ^^ e))=true → e=a by decide)
    _ _ _ _ _ g h

theorem periodic (t i u k : Nat) : selector t i (u+4*k)=selector t i u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,stable,ih]

def choose (t i : Nat) :=
  if selector t i 0 then 0 else if selector t i 1 then 1 else if selector t i 2 then 2 else 3

theorem picked (t i : Nat) : choose t i<4 ∧ selector t i (choose t i)=true := by
  have z := steps t i 0
  simp only [Nat.zero_add] at z
  unfold choose
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  rename_i a b c
  simp [a,b,c] at z
  exact ⟨by decide,z⟩

theorem selected (t i k : Nat) :
    parity i (delta t i (choose t i+4*k) 1)=true :=
  (periodic _ _ _ _).trans (picked t i).2

theorem allLower (t i k : Nat) (j : Nat) (l : j<i) :
    essential i j (delta t i (choose t i+4*k) 1) :=
  each _ _ (selected _ _ _) j l

end Rule30.WriteChain.Bank.Degree
