import Rule30.CouplerStripeSelectBankVoteFlowResult
import Rule30.CouplerStripeGate

/-! Set a single physical column low forever by choosing one new initial
bit for each tick. The infinite row is only a device for proving existence.
The eventual joining theorem uses a finite part of the construction. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Dark (x : Row) (a : Int) (t : Nat) := ∀u : Nat,t≤u → Rule30.run x u a=false

def clear (x : Row) (r : Int) (t : Nat) :=
  if right x t r then change x r else x

theorem clearSpec (x : Row) (r : Int) (t : Nat) :
    Shared (r+1) (clear x r t) x ∧ right (clear x r t) t r=false := by
  rw [clear]
  cases e : right x t r with
  | false => exact ⟨fun _ _ => rfl,e⟩
  | true =>
    have h := Switch.Register.flip (eastern x r) t
    rw [oppositeAt,e] at h
    exact ⟨eastern x r,(show ∀a b : Bool,(a ^^ true)=(!b ^^ b) → a=false by decide) _ _ h⟩

def fill (x : Row) (r : Int) (t : Nat) : Nat → Row
  | 0 => x
  | n+1 => clear (fill x r t n) (site r n) (t+n)

def west (x : Row) (r : Int) (t : Nat) : Row := fun z =>
  fill x r t (r-z+1).toNat z

theorem stable (x : Row) (r : Int) (t n m : Nat) (z : Int)
    (l : (r-z+1).toNat≤n) (h : n≤m) : fill x r t m z=fill x r t n z := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    rw [fill,(clearSpec _ _ _).1 z (by unfold site;omega),ih (by omega)]

theorem agrees (x : Row) (r : Int) (t n : Nat) :
    Shared (site r n+1) (west x r t) (fill x r t n) := by
  intro z l
  exact (stable x r t _ _ z (Nat.le_refl _) (by unfold site at l;omega)).symm

theorem column (x : Row) (r : Int) (t : Nat) :
    ∃y,Shared (r+1) y x ∧ Dark y (r+↑t) t := by
  refine ⟨west x r t,by simpa [fill,site] using agrees x r t 0,?_⟩
  intro u l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  have h := (agrees x r t (n+1)).after (t+n) (site r n) (by unfold site;omega)
  have e : right (west x r t) (t+n) (site r n)=false :=
    h.trans (clearSpec _ _ _).2
  rwa [right,show site r n+↑(t+n:Nat)=r+↑t by unfold site;omega] at e

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
