import Rule30.CouplerStripeSelectBankVoteEastBitChannel

/-! The first NAND input arms the receiver. The low
setting repeats the slot. With the high setting the transported
CNOT bit selects either the next slot or a deeper one. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Choice (x : Row) (s : Nat) (b k z : Bool) (r : Nat) (c : Bool) : Prop where
  visit : Visit x s r c
  link : Link x s r c
  stays : b=false → r=8 ∧ c=false ∧ Rise.first x s r c=false
  near : b=true → k=false → r=9 ∧ c=false ∧
    Rise.first x s r c=z ∧ Rise.first x s r c=right x (s+1) (-19)
  far : b=true → k=true → 10≤r ∧ ((r=10 ∧ c=true) ↔ z=false)

variable {x : Row} {b k z c : Bool} {r s : Nat}

theorem closest (g : Depth.Gap (right x s) r c) {i : Int} (m : i<0)
    (w : right x s i=true) (f : ∀j : Int,i<j → j<0 → right x s j=false) :
    Depth.spot r c=i := by
  have := Depth.nearSpot r c
  have := g.size
  rcases Int.lt_trichotomy (Depth.spot r c) i with l|e|l
  · rw [g.clear _ l m] at w
    contradiction
  · exact e
  have y := g.mark
  rw [f _ l (by omega)] at y
  contradiction

theorem choice (u : Receive x s b k z) (v : Visit x s r c) (g : Link x s r c) :
    Choice x s b k z r c := by
  refine ⟨v,g,?_,?_,?_⟩
  · intro l
    subst b
    have h := closest v.gap (i:=-16) (by decide) u.first
      (fun _ m y => u.clear _ (by omega) y)
    obtain ⟨rfl,rfl⟩ : r=8 ∧ c=false := by
      cases c <;> simp [Depth.spot] at h ⊢ <;> omega
    rw [g.answer,Depth.data,show Depth.slot 8= -17 by decide,u.second]
    exact ⟨rfl,rfl,rfl⟩
  · intro l a
    subst b
    subst k
    have h := closest v.gap (i:=-18) (by decide) u.third (by
      intro i m y
      by_cases p : -15≤i
      · exact u.clear _ p y
      obtain rfl|rfl : i= -16 ∨ i= -17 := by omega
      · exact u.first
      exact u.second)
    obtain ⟨rfl,rfl⟩ : r=9 ∧ c=false := by
      cases c <;> simp [Depth.spot] at h ⊢ <;> omega
    rw [g.answer,Depth.data,show Depth.slot 9= -19 by decide,u.target,u.write]
    cases z <;> decide
  intro l a
  subst b
  subst k
  have w : Depth.spot r c< -18 := by
    have := Depth.nearSpot r c
    have := v.size
    have e := v.gap.mark
    by_cases p : -15≤Depth.spot r c
    · rw [u.clear _ p (by omega)] at e
      contradiction
    by_cases f : Depth.spot r c< -18
    · exact f
    obtain y|y|y : Depth.spot r c= -16 ∨ Depth.spot r c= -17 ∨ Depth.spot r c= -18 := by omega
    · rw [y,u.first] at e;contradiction
    · rw [y,u.second] at e;contradiction
    rw [y,u.third] at e
    contradiction
  have q : 9<r := by have := Depth.nearSpot r c;omega
  have y := Rise.oneMore (k:=8) v.gap q
  rw [Rise.target,show Depth.slot 8-2= -19 by decide,u.target,Bool.xor_true,
    Bool.not_eq_true'] at y
  exact ⟨q,y⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
