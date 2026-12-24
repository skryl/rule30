import Rule30.CouplerStripeRisePayloadDecision

/-! A genuine far write controls a later use of the same
ray as a marker, a fresh payload transfer, and the exact tie
alarm. Three initial cells suffice for every Boolean assignment
of two computed results and the independent new target. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m k n : Nat} {x : Row} {a p q : Bool}

theorem supports (v : Rise.At m k a) (h : Hole m (slot k)) :
    ∃p q,Rise.Supports m k a p q := by
  obtain ⟨j,b,y⟩ := Rise.existsAt (m+1)
  have l := earlierThan h (i:=spot j b) ⟨j,b,y,rfl⟩
  have d := Depth.nearSpot j b
  exact Rise.advancing v y (by unfold slot at l;omega)

theorem control (v : Rise.At m k a) (h : Hole m (slot k)) (f : Rise.Patch x k n) :
    Rise.Sent x m k a ∧
    right x (Rise.pulse (m+1)) (slot k)=(Rise.first x (Rise.pulse m) k a ^^ polarity m k a) ∧
    (Visit x (Rise.pulse (m+1)) (slot k) ↔ Port x (date m (slot k)) (slot k)) ∧
    (Port x (date m (slot k)) (slot k) ↔ Rise.first x (Rise.pulse m) k a≠polarity m k a) ∧
    (Port x (date m (slot k)) (slot k) →
      FirstAlarm x (date m (slot k)) ∧
      Flow.Link x (Rise.pulse (m+1)) (k+1) true true ∧
      Rise.first x (Rise.pulse (m+1)) (k+1) true=(!Rise.target x (Rise.pulse (m+1)) k)) := by
  obtain ⟨_,_,g⟩ := supports v h
  obtain ⟨_,_,y⟩ := g x n f
  refine ⟨y.source,carried h f a,(hit v.1 h f).trans (exactPort v.1 h f).symm,?_,
    gate v.1 h f y⟩
  rw [exactPort v.1 h f,←reply f m a]
  exact (show ∀s t : Bool,(s ^^ t)=true ↔ s≠t by decide) _ _

theorem tests (v : Rise.At m k a) (h : Hole m (slot k)) (u : Rise.Supports m k a p q)
    (r w z : Bool) :
    ∃x j b,Rise.Case x m k a p q r w z j b ∧
      (Port x (date m (slot k)) (slot k) ↔ r≠polarity m k a) ∧
      (r≠polarity m k a →
        FirstAlarm x (date m (slot k)) ∧ j=k+1 ∧ b=true ∧
        Rise.first x (Rise.pulse (m+1)) (k+1) true=(!z)) := by
  obtain ⟨y,j,b,e⟩ := Rise.truth u r w z
  obtain ⟨_,_,_,c,f⟩ := control v h e.patch
  rw [e.firstOutput] at c
  refine ⟨y,j,b,e,c,?_⟩
  intro d
  have g := c.mpr d
  obtain ⟨l,t⟩ := (select v.1 h e.patch e.branch).mp g
  obtain ⟨a,_,m⟩ := f g
  exact ⟨a,l,t,by rwa [e.third] at m⟩

theorem unbounded (d : Nat) :
    ∃m k a p q,d<m ∧ d<k ∧ Rise.At m k a ∧ Hole m (slot k) ∧
      Rise.Supports m k a p q ∧
      (∀r w z : Bool,∃x j b,Rise.Case x m k a p q r w z j b ∧
        (Port x (date m (slot k)) (slot k) ↔ r≠polarity m k a) ∧
        (r≠polarity m k a →
          FirstAlarm x (date m (slot k)) ∧ j=k+1 ∧ b=true ∧
          Rise.first x (Rise.pulse (m+1)) (k+1) true=(!z))) ∧
      FirstAlarm (raise (slot k)) (date m (slot k)) ∧ (∀t,¬Report seed t) := by
  obtain ⟨m,l,_,k,a,v,h⟩ := frequent (2*d+1)
  obtain ⟨p,q,g⟩ := supports v h
  have z := h.bound
  obtain ⟨c,f⟩ := h.input
  exact ⟨m,k,a,p,q,by omega,by unfold slot at z;omega,v,h,g,tests v h g,
    (h.alarm c f).2,(quietIff Pivot.original).mpr seedWide⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
