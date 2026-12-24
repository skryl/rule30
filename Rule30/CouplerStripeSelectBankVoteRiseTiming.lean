import Rule30.CouplerStripeSelectBankVoteRiseChoice

/-! With both transmitted bits fixed, changing the
next literal target changes the timing choice made after the
selected write. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y : Row} {k n j s t : Nat} {a : Bool}

theorem prefixOf (h : Shared (Depth.slot k+1) x y)
    (u : first x s k a=first y s k a) (v : second x s k a=second y s k a) :
    Shared (Depth.slot k-1) x y := by
  obtain ⟨p,q⟩ := (transmitted h s 0 a).mp ⟨u,v⟩
  rw [primary,primary,Switch.Register.start,Switch.Register.start] at p
  rw [secondary,secondary,Switch.Register.start,Switch.Register.start] at q
  intro i l
  by_cases b : i=Depth.slot k-1
  · rw [b,q]
  by_cases c : i=Depth.slot k
  · rw [c,p]
  exact h _ (by omega)

theorem wait (f : Patch x k n) (g : Patch y k j)
    (u : first x s k a=first y s k a) (v : second x s k a=second y s k a)
    (z : target x t k≠target y t k) (b : Bool) :
    Fork.nextWait x t (k+1) b=0 ↔ Fork.nextWait y t (k+1) b≠0 := by
  have p := prefixOf (agree f g) u v
  have h : Flow.site (Depth.slot (k+1)) 0=Depth.slot k-2 := by
    unfold Depth.slot Flow.site;omega
  have r : Shared (Flow.site (Depth.slot (k+1)) 0+1) x y := fun i l => p _ (by omega)
  have e : x (Flow.site (Depth.slot (k+1)) 0)=(!y (Flow.site (Depth.slot (k+1)) 0)) := by
    have q := same r 0 t
    rw [Switch.Register.start,Switch.Register.start,h] at q
    rw [h]
    exact (show ∀b c : Bool,b≠c → b=(!c) by decide) _ _ (fun e => z (q.mp e))
  have l := Flow.negative k
  have w := Flow.inherits (Flow.beacon true) (Flow.outside g) (by omega)
  exact Flow.opposite w (by have := Flow.negative (k+1);omega) r e _

theorem oneMore (h : Depth.Gap (right x t) j a) (u : k+1<j) :
    (j=k+2 ∧ a=true) ↔ target x t k=true := by
  have l := Depth.nearSpot j a
  constructor
  · rintro ⟨e,b⟩
    rw [target,show Depth.slot k-2=Depth.spot j a by
      rw [b];simp [Depth.slot,Depth.spot];omega,h.mark]
  intro z
  by_cases v : Depth.spot j a<Depth.slot k-2
  · rw [target,h.clear _ v (by unfold Depth.slot;omega)] at z
    contradiction
  cases a <;> simp [Depth.spot,Depth.slot] at v ⊢ <;> omega

end Rule30.WriteChain.Select.Bank.Vote.Rise
