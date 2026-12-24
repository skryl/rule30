import Rule30.CouplerStripeRisePayloadPort

/-! A high signed reply is the new marker itself, on the odd
side of the very next slot. The target one cell pair farther west
is complemented and returned into the next gate chain. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {k n m j : Nat} {a b p q : Bool}

theorem side (k : Nat) : spot (k+1) true=slot k := by
  simp [spot,slot]
  omega

theorem hit (l : 8≤k) (h : Hole m (slot k)) (f : Rise.Patch x k n) :
    Visit x (Rise.pulse (m+1)) (slot k) ↔ x (slot k)=true := by
  have p := Rise.input l f
  have r : 0<2^(m+1) := Nat.pow_pos (by decide)
  rw [Track.pulseEq]
  constructor
  · intro y
    cases z : x (slot k) with
    | false => exact False.elim (off h f z r y)
    | true => rfl
  exact fun z => (h.begins p (set f z)).visit

theorem select (l : 8≤k) (h : Hole m (slot k)) (f : Rise.Patch x k n)
    (v : Rise.Branch x m k a p q j b) :
    Port x (date m (slot k)) (slot k) ↔ j=k+1 ∧ b=true := by
  rw [exactPort l h f,←hit l h f]
  have u := v.moves
  constructor
  · intro y
    have z := (Visit.unique (i:=spot j b) (j:=slot k)
      (x:=x) (n:=Rise.pulse (m+1)) ⟨j,b,by omega,v.next,rfl⟩ y)
    cases b <;> simp [spot,slot] at z ⊢ <;> omega
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,by omega,v.next,side k⟩

theorem gate (l : 8≤k) (h : Hole m (slot k)) (f : Rise.Patch x k n)
    (v : Rise.Branch x m k a p q j b) (g : Port x (date m (slot k)) (slot k)) :
    FirstAlarm x (date m (slot k)) ∧
      Flow.Link x (Rise.pulse (m+1)) (k+1) true true ∧
      Rise.first x (Rise.pulse (m+1)) (k+1) true=
        (!Rise.target x (Rise.pulse (m+1)) k) := by
  obtain ⟨rfl,rfl⟩ := (select l h f v).mp g
  have r := (exactPort l h f).mp g
  refine ⟨(h.alarm (Rise.input l f) (set f r)).2,v.next,?_⟩
  rw [v.delivers rfl,v.operation,v.selects.mp rfl]
  simp

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
