import Rule30.DoubleRelayBobbinTrackLatchOrderTrain

/-! Only the Boolean order of two consecutive intervals is passed to
the final detector. Any failed comparison is forgotten after twenty
further comparisons. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P v : Word} {H : Prop} {launch : Bool} {r : Nat} {y : Nat → Nat}

theorem progression (h : Emitter P v H) (q : Accurate 2 (Clock.trace P v launch) y r)
    {j : Nat} (s : iterateSource CTS.next (initial P v) (r+j)=seed P) (i : Nat) :
    Three y (j+i) ↔ i%40=0 := by
  constructor
  · rintro ⟨a,b,d⟩
    have t : Triple (initial P v) (r+j+i) := by
      unfold Triple
      rw [Nat.add_assoc r j,Nat.add_assoc r (j+i) 10,Nat.add_assoc r (j+i) 20]
      exact ⟨real h q _ a,real h q _ b,real h q _ d⟩
    have k := Triple.later s (Nat.le_add_right _ _) t
    rw [Nat.add_sub_cancel_left,triple_iff] at k
    exact k
  intro z
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero z
  have d : iterateSource CTS.next (initial P v) (r+(j+40*n))=seed P := by
    rw [←Nat.add_assoc,Code.plus,s,cycle]
  exact ⟨falls h q d (k:=0) (by omega),falls h q d (by omega),falls h q d (by omega)⟩

theorem exact (h : Emitter P v H) (q : Accurate 2 (Clock.trace P v launch) y r)
    (t : Nat) : (∃i,t≤i ∧ Three y i) ↔ H := by
  constructor
  · rintro ⟨_,_,g⟩;exact sound h q g
  intro g
  obtain ⟨j,d⟩ := h.stable g
  let i := j+40*(t+r)-r
  have s : iterateSource CTS.next (initial P v) (r+i)=seed P := by
    rw [show r+i=j+40*(t+r) by unfold i;omega]
    exact (d _).1
  exact ⟨i,by unfold i;omega,(progression h q s 0).mpr rfl⟩

theorem cadence (h : Emitter P v H) (q : Accurate 2 (Clock.trace P v launch) y r) :
    (∃j,∀i,Three y (j+i) ↔ i%40=0) ↔ H := by
  constructor
  · rintro ⟨j,d⟩;exact sound h q ((d 0).mpr rfl)
  intro g
  obtain ⟨j,d⟩ := h.stable g
  refine ⟨j+39*r,progression h q ?_⟩
  rw [show r+(j+39*r)=j+40*r by omega]
  exact (d r).1

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fixed (q : Accurate 2 (Clock.trace Fixed.P (Fixed.word p s) launch) y r) (t : Nat) :
    (∃i,t≤i ∧ Three y i) ↔ Halts (Two.step p) (Two.stopped p) s :=
  exact (Fixed.correct p s) q t

theorem script (q : Accurate 2 (Clock.trace Script.P (Script.word p s) launch) y r) (t : Nat) :
    (∃i,t≤i ∧ Three y i) ↔ Halts (Two.step p) (Two.stopped p) s :=
  exact (Script.correct p s) q t

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order
