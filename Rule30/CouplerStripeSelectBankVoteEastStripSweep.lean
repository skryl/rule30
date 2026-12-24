import Rule30.CouplerStripeSelectBankVoteEastStripBase

/-! A high followed by a long blank interval advances
through it at two sites per tick in the left-moving frame.
The interval cannot stay blank across a short return. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray

variable {x : Row} {t p m : Nat} {i : Int}

theorem sweep (n : Nat) (h : ray x t i=true)
    (e : ∀j : Int,i<j → j≤i+2*↑n → ray x t j=false) :
    ray x (t+n) (i+2*↑n)=true := by
  induction n generalizing t i with
  | zero => simpa using h
  | succ n ih =>
    have b : ray x (t+1) (i+2)=true := by
      rw [Carrier.advance,Int.add_sub_cancel,h,e _ (by omega) (by omega),e _ (by omega) (by omega)]
      rfl
    rw [show t+(n+1)=t+1+n by omega,show i+2*↑(n+1:Nat)=i+2+2*↑n by omega]
    apply ih b
    intro j l v
    rw [Carrier.advance,e _ (by omega) (by omega),e _ (by omega) (by omega),
      e _ (by omega) (by omega)]
    rfl

theorem last (h : Flow.Edge x 0) (t m : Nat) :
    ∃r : Nat,r≤m ∧ ray x t r=true ∧ ∀u : Nat,r<u → u≤m → ray x t u=false := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,by rw [Int.natCast_zero,(fixed h _).1],
      fun _ l v => False.elim (by omega)⟩
  | succ m ih =>
    cases e : ray x t ↑(m+1:Nat) with
    | true => exact ⟨m+1,Nat.le_refl _,e,fun _ l v => False.elim (by omega)⟩
    | false =>
      obtain ⟨r,l,b,u⟩ := ih
      refine ⟨r,by omega,b,?_⟩
      intro i a c
      by_cases d : i=m+1
      · rw [d,e]
      exact u _ a (by omega)

theorem visible (h : Flow.Edge x 0) (b : 0<p) (f : Loop x ↑(m+2*p:Nat) t p) :
    ∃j : Nat,m≤j ∧ j≤m+2*p ∧ ray x t j=true := by
  by_cases e : ∃j : Nat,m≤j ∧ j≤m+2*p ∧ ray x t j=true
  · exact e
  obtain ⟨r,l,v,w⟩ := last h t m
  have z (j : Int) (u : ↑r<j) (a : j≤↑r+2*↑p) : ray x t j=false := by
    have q : (↑j.toNat:Int)=j := by omega
    by_cases c : j.toNat≤m
    · rw [←q]
      exact w _ (by omega) c
    cases g : ray x t j with
    | false => rfl
    | true => exact False.elim (e ⟨j.toNat,by omega,by omega,by rw [q,g]⟩)
  have g := sweep p v z
  rw [f _ (by omega),z _ (by omega) (by omega)] at g
  contradiction

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
