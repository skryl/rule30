import Rule30.DoubleTapeRemoteBeatStock

/-! A five-site receiver and a break in a single periodic column.
Both operate on every ordinary tick, with no length argument. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open HiddenTile HiddenTile.Elm

structure Observation (z : Row) (p : Int) (n : Nat) (q : Bool) : Prop where
  word : ∀ t, (q=false → t≤n-40) → (detector.fires (run z t) ↔ t=n-40 ∧ q=false)
  beat : ∀ t, (q=false → t≤n-18) → (run z t 0≠bit (p+10*t) ↔ t=n-18 ∧ q=false)

variable {x : Row} {T m t : Nat} {q : Bool}

theorem result (h : Terminal x T q) (large : index T≤m) :
    Observation (column x m) (phaseAt T m) (date T m) q := by
  have pos : 0<m := by unfold index at large;omega
  constructor
  · intro t b
    unfold date at *
    by_cases l : t<T+78
    · exact iff_of_false (silent (before h large l)) (by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [late]
    have a := h.lane
    cases q
    · have r := (arrival a pos (t:=u) (by have := b rfl;omega)).2 (by have := b rfl;omega)
      rw [r,and_iff_left rfl]
      omega
    exact iff_of_false (silent (east a pos u)) (by simp)
  intro t b
  unfold date at *
  by_cases l : t<T+78
  · have r := before h large l 0
    dsimp at r
    rw [Int.add_zero] at r
    rw [r]
    exact iff_of_false (by simp) (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [late,shift,Int.zero_add,aligned]
  have a := h.lane
  cases q
  · rw [(arrival a pos (t:=u) (by have := b rfl;omega)).1,and_iff_left rfl]
    omega
  have r := east a pos u 0
  dsimp at r
  rw [Int.add_zero,Int.zero_add] at r
  rw [r]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
