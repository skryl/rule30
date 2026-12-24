import Rule30.CouplerStripeSelectBankVoteTripleOrbit

/-! The usual scan word together with one earlier site
picks out exactly the short visits. The strict eastern continuation
through that site is independent of the three operands. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

def Mark (x : Row) := Depth.Launch x ∧ x (-3)=true

variable {x : Row} {c a b : Bool}

theorem launch (h : Packed x (slate c a b)) (t : Nat) :
    Depth.Launch (right x t) ↔ t%4096=0 := by
  have e : Shared (Depth.slot 2+1) (right x t) (right (Depth.base true) t) := (east h).after t
  rw [Depth.visible e,Depth.launches]

theorem once (h : Packed x (slate c a b)) (n : Nat) :
    right x (4096*n) (-3)=Depth.odd n := by
  rw [(east h).after _ _ (by decide)]
  exact (Depth.near true n).2.2.1

theorem exactMark (h : Packed x (slate c a b)) (t : Nat) :
    Mark (right x t) ↔ t%8192=4096 := by
  rw [Mark,launch h]
  constructor
  · rintro ⟨l,u⟩
    have y := once h (t/4096)
    rw [show 4096*(t/4096)=t by omega,u,Depth.odd,eq_comm,decide_eq_true_eq] at y
    omega
  intro e
  have y := once h (t/4096)
  rw [show 4096*(t/4096)=t by omega,Depth.odd,decide_eq_true (by omega)] at y
  exact ⟨by omega,y⟩

theorem written (g : Packed x (call c a b)) : Shared (-4) x (Depth.epoch true 1) := by
  intro i l
  rw [show i= -4+↑(i+4).toNat by omega,head g,Depth.visit]
  rfl

theorem short (g : Packed x (call c a b)) : Depth.Scan x false 2 true := by
  have y := Depth.existsGap true 1 (by decide)
  obtain ⟨k,f,_,u⟩ := y
  have l := u.size
  have e := Depth.nearSpot k f
  have z : Depth.epoch true 1 (-3)=true := (Depth.near true 1).2.2.1
  have w := u.mark
  have m : Depth.spot k f= -3 := by
    by_cases h : Depth.spot k f< -3
    · rw [u.clear _ h (by decide)] at z
      contradiction
    omega
  have q : k=2 ∧ f=true := by
    cases f <;> simp [Depth.spot] at m ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := q
  exact Depth.nearby u (written g)

end Rule30.WriteChain.Select.Bank.Vote.Triple
