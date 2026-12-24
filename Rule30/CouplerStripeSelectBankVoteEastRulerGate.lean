import Rule30.CouplerStripeSelectBankVoteEastRulerDecision

/-! At every tested marker, the raw Rule 30 bit is a
fixed-polarity copy of the delivered answer and of its immediate
flag. The selected write feeds a further live chain. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

variable {x : Row} {j m i k : Nat} {p r : Point} {q : Nat → Point}
variable {f : Nat → Nat → Bool}

theorem Disagrees.test (u : Disagrees f m k) :
    Index.Match (f m) (reference f) i ↔ i≤k := by
  refine ⟨fun g => ?_,fun l t b => u.1 t (by omega)⟩
  by_cases e : k<i
  · exact False.elim (u.2 (g _ e))
  omega

theorem Disagrees.copy (u : Disagrees f m k) (l : i≤k) :
    (f m i ^^ reference f i)=decide (i=k) := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst i
    rw [decide_eq_true rfl]
    exact (show ∀a b : Bool,a≠b → (a ^^ b)=true by decide) _ _ u.2
  rw [u.1 _ e,decide_eq_false (Nat.ne_of_lt e)]
  simp

theorem Reads.raw (u : Reads x j p q m k r) (h : Seed x j) (a : Levels x p q) (l : i≤k) :
    right x r.tick (Bridge.marker (q i))=decide (i=k) := by
  have v : Visit x r.tick r.slot r.side := u.destination
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst i
    rw [←u.marker,decide_eq_true rfl]
    exact v.gap.mark
  rw [decide_eq_false (Nat.ne_of_lt e)]
  have s := a.far h e
  rw [←u.marker] at s
  have d : Visit x (q i).tick (q i).slot (q i).side := a.visits i
  have := Bridge.atMarker (q i)
  have := d.size
  exact v.gap.clear _ s (by omega)

theorem Reads.gate (u : Reads x j p q m k r) (h : Seed x j) (a : Levels x p q) (l : i≤k) :
    let f := answers x j p q
    let g := flags x j p q
    let mark := right x r.tick (Bridge.marker (q i))
    mark=(f m i ^^ reference f i) ∧ mark=(g m i ^^ reference g i) := by
  dsimp only
  rw [u.raw h a l,u.word.copy l,u.timing.copy l]
  exact ⟨rfl,rfl⟩

theorem instant (v : Bridge.Ready x r) :
    right x (r.tick+1) (Depth.slot r.slot)=(!right x r.tick (Depth.slot r.slot)) := by
  have d : Visit x r.tick r.slot r.side := v
  have f := d.gap.mark
  rw [Switch.Register.advance]
  have e : Depth.spot r.slot r.side=Depth.slot r.slot+1 ∨
      Depth.spot r.slot r.side=Depth.slot r.slot+2 := by
    cases r.side <;> simp [Depth.spot,Depth.slot] <;> omega
  rcases e with e|e <;> rw [e] at f <;> simp [f]

theorem Reads.write (u : Reads x j p q m k r) (h : Seed x j) :
    Bridge.output x j r 0=right x (r.tick+1) (Depth.slot r.slot) := by
  rw [instant u.destination]
  exact (u.active h).1.answer

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
