import Rule30.DoubleRelayPortDelay

/-!
The terminal digit in a written packet controls the next instruction's
output for every rotation. The same command tape reappears at every
subsequent station return, even when the two outputs never coincide.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay

variable {a : Phase} {i : Nat} {x y : Row} {b : Bool} {s q : State}

theorem Slot.receipt (h : Slot a i x s) (n : Nat) :
    Ready a (i+n) (run x (6566*n+5903)) (future a i s n) := by
  rw [run_add]
  exact (h.advance n).convert

theorem Slot.sameTape (h : Slot a i x s) (g : Slot a i y q) (n : Nat) (j : Int)
    (lo : j< -2) : run x (6566*n+5903) j=run y (6566*n+5903) j := by
  have e := ((h.receipt n).1 (j+2) (by omega)).trans ((g.receipt n).1 (j+2) (by omega)).symm
  rwa [shift,shift,show j+2+ -2=j by omega] at e

theorem Slot.live (h : Slot a i x (pending b)) :
    Live a (config a i (pending b)) x := by
  refine ⟨i,pending b,rfl,?_,.inr h⟩
  exact (show ∀ (p : Phase) (r : Bool), allowed p (pending r)=true by decide) _ _

theorem Slot.consumed (h : Slot a i x (pending b)) :
    let q := action (control a i) (pending b)
    x (-301)=b ∧ run x 5903 7=b ∧
      Pent.read (run x 5903)=pending b ∧
      CTS.next (config a i (pending b))=config a (i+1) q ∧
      Slot a (i+1) (run x 6566) q ∧
      (alarm q).fires (run x 7021) ∧
      Pent.read (run x 12469)=q := by
  have e := h.next.seen
  have r := h.next.returned
  rw [←run_add] at e r
  exact ⟨h.bit.1,h.bit.2,h.returned,
    ordinary _ _ _ ((show ∀ (p : Phase) (r : Bool), allowed p (pending r)=true by decide) _ _)
      (fun v => absurd ((halted _ _ _).mp v) (by cases b <;> decide)),
    h.next,e.read.mpr rfl,r⟩

theorem Slot.cause (h : Slot a i x (pending b)) :
    (∀ j, flip x j≠x j ↔ j= -301) ∧
      (∀ n, ∀ j< -2, run x (6566*n+5903) j=run (flip x) (6566*n+5903) j) ∧
      run x 5903 7≠run (flip x) 5903 7 ∧
      Pent.read (run x 12469)≠Pent.read (run (flip x) 12469) ∧
      (alarm (action (control a i) (pending b))).fires (run x 7021) ∧
      ¬(alarm (action (control a i) (pending b))).fires (run (flip x) 7021) := by
  have e : action (control a i) (pending b)≠action (control a i) (pending (!b)) :=
    (show ∀ (p : Phase) (r : Bool), action p (pending r)≠action p (pending (!r)) by decide) _ _
  obtain ⟨_,u,_,_,_,f,r⟩ := h.consumed
  obtain ⟨_,v,_,_,_,_,s⟩ := h.switched.consumed
  refine ⟨one x,h.sameTape h.switched,by rw [u,v];cases b <;> decide,by rwa [r,s],f,?_⟩
  have g := h.switched.next.seen
  rw [←run_add] at g
  exact fun z => e (g.read.mp z).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
