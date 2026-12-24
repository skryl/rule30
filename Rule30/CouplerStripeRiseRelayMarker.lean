import Rule30.CouplerStripeRiseRelayReady
import Rule30.CouplerStripeRiseRelayGates

/-! At this particular marker the two raw input bits admit
an exact test. Equality forbids even a single visit there, for
every choice of the cells farther west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {m e n a s : Nat} {i j : Int} {u z : Bool}

theorem absent (h : Setup m i e) (d : Shared (i-1) x (frame seed a)) :
    ¬Hit x (i-1) := by
  rintro ⟨s,l,y⟩
  have v := d.after (tick s)
  change Shared (i-1) (frame x s) (frame (frame seed a) s) at v
  rw [add] at v
  have q : First (frame seed (a+s)) (i-1) :=
    ⟨y.first.neg,(v _ (Int.le_refl _)).symm.trans y.first.bit,
      fun j f r => (v _ (by omega)).symm.trans (y.first.clear _ f r)⟩
  have g := observed Pivot.original (show 0<a+s by omega) q
  obtain ⟨k,w,b⟩ := Track.factor (a+s) (by omega)
  obtain ⟨j,r⟩ := rank k
  rw [b] at g
  exact h.gap.missing ⟨k,by rwa [g.unique (r.occurs w)]⟩

theorem multiple (m a : Nat) :
    ∃s,0<s ∧ Pair.Script.Index a (m+1) s := by
  have l : 0<2^(m+1) := Nat.pow_pos (by decide)
  have f : 2*a+1≤unit (m+1) a := Nat.le_mul_of_pos_left _ l
  exact ⟨unit (m+1) a-a,by omega,a,by omega⟩

theorem marked (p : Pins x i e u z) (h : Setup m i e) (g : Pivot.Edge x) :
    (Hit (row x e) (i-1) ↔ z≠u) ∧ (Last (row x e) (i-1) ↔ z≠u) := by
  by_cases d : z=u
  · subst z
    have w := absent h (openSide p h)
    exact ⟨iff_of_false w (by simp),iff_of_false (fun f => w f.1) (by simp)⟩
  obtain ⟨s,l,y⟩ := multiple m (shift m u)
  have v := (locked p h g d).last l y
  exact ⟨iff_of_true v.1 d,iff_of_true v d⟩

theorem xorPort (p : Pins x i e u z) (h : Setup m i e) (g : Pivot.Edge x) :
    (∃t,Payload.Port (row x e) t (i-1)) ↔ z≠u := by
  have r := ready p h g
  rw [←(marked p h g).2]
  constructor
  · rintro ⟨_,a⟩
    exact a.result r
  intro y
  obtain ⟨s,w⟩ := minimal y
  exact ⟨_,Payload.via r y (train r w h.gap.stride).first.1⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
