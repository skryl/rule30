import Rule30.TrackOriginClock
import Rule30.DoubleRelayBobbinTrackLatchOrderSpot

/-! The literal immutable header separates input orbits and multiplies
all read gaps by one common factor. The reader need not know that factor. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order
open HiddenTile.Ivy.Fifo (Word)
open TrackClock (gap)
set_option Elab.async false

variable {P v : Word} {H : Prop} {d r : Nat} {y : Nat → Nat}

theorem literal (h : Emitter P v H)
    (q : Accurate d (TrackOrigin.dates (table P) (Weave.input v)) y r) :
    Accurate d (Clock.trace P v false) y r := by
  obtain ⟨a,b,l,u,f⟩ := q
  refine ⟨a,b*2^((Weave.input v).length+1),l,Nat.mul_pos u (Nat.two_pow_pos _),?_⟩
  intro i
  have z := f i
  have m : ∀ k,HiddenTile.Ivy.Fifo.line (table P) (Weave.input v) k≠[] := h.ongoing
  rw [gap,TrackOrigin.date (m _),TrackOrigin.date (m _),
      Nat.add_sub_add_left,←Nat.mul_sub,←Nat.mul_assoc b] at z
  exact z

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem literal_window (q : Accurate 64 (TrackOrigin.literalClock p s) y r) :
    (∃t,∀m,t≤m → ∃i,m≤i ∧ i<m+40 ∧ Spot y i) ↔ Halts (Two.step p) (Two.stopped p) s :=
  spot_window (Script.correct p s) (literal (Script.correct p s) q)

theorem literal_sound (q : Accurate 64 (TrackOrigin.literalClock p s) y r)
    {i : Nat} (g : Spot y i) : Halts (Two.step p) (Two.stopped p) s :=
  spot_sound (Script.correct p s) (literal (Script.correct p s) q) g

theorem literal_cadence (q : Accurate 2 (TrackOrigin.literalClock p s) y r) :
    (∃j,∀i,Three y (j+i) ↔ i%40=0) ↔ Halts (Two.step p) (Two.stopped p) s :=
  cadence (Script.correct p s) (literal (Script.correct p s) q)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order
