import Rule30.DoubleRelayBobbinTrackLatchOrderMissDrift

/-! Lossy reception with arbitrary starting phase. After lock, every
42 retained dates contain a self-contained three-date report. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (gap)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

variable {r y : Nat → Nat}

def Frequent (y : Nat → Nat) :=
  ∃t,∀m,t≤m → ∃i,m≤i ∧ i<m+40 ∧ Hit y i

theorem steady (h : Emitter P v H) (s : Span r) (g : Drift (T P v l) r y) (z : H) :
    Frequent y := by
  obtain ⟨j,k⟩ := h.stable z
  refine ⟨j,?_⟩
  intro m l0
  have f := s.lower 0 m
  rw [Nat.zero_add] at f
  let n := (r m-j+5)/40
  let u := j+40*n+34
  have z1 : r m≤u := by unfold u n;omega
  have z2 : u<r (m+40) := by have := s.lower m 40;unfold u n;omega
  obtain ⟨i,d,e,b,c⟩ := covers z1 z2
  refine ⟨i,d,e,fires h s g b c ?_⟩
  rw [F,show u=j+40*n+34 from rfl,Code.plus,(k n).1]
  exact (exact34 P).1

def Detects (y : Nat → Nat) (H : Prop) :=
  ((∃i,Hit y i) ↔ H) ∧ (Frequent y ↔ H)

theorem detects (h : Emitter P v H) (s : Span r) (g : Drift (T P v l) r y) :
    Detects y H := by
  have f : Frequent y → ∃i,Hit y i := by
    rintro ⟨t,w⟩
    obtain ⟨i,_,_,q⟩ := w t (Nat.le_refl _)
    exact ⟨i,q⟩
  have k : (∃i,Hit y i) → H := by rintro ⟨_,p⟩;exact sound h s g p
  exact ⟨⟨k,fun t => f (steady h s g t)⟩,⟨fun t => k (f t),steady h s g⟩⟩

theorem literal (h : Emitter P v H) (s : Span r)
    (g : Drift (TrackOrigin.dates (table P) (Weave.input v)) r y) :
    Detects y H := by
  have m : ∀ k,line (table P) (Weave.input v) k≠[] := h.ongoing
  have w : TrackOrigin.dates (table P) (Weave.input v) =
      fun k => TrackOrigin.age (table P) (Weave.input v) +
      2^((Weave.input v).length+1)*T P v false k :=
    funext fun k => TrackOrigin.date (m k)
  rw [w] at g
  exact detects h s (affine (Nat.two_pow_pos _) _ g)

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))

theorem fixed (s : Span r) (g : Drift (T Fixed.P (Fixed.word p z) l) r y) :
    Detects y (Halts (Two.step p) (Two.stopped p) z) :=
  detects (Fixed.correct p z) s g

theorem script (s : Span r) (g : Drift (T Script.P (Script.word p z) l) r y) :
    Detects y (Halts (Two.step p) (Two.stopped p) z) :=
  detects (Script.correct p z) s g

theorem separate (s : Span r) (g : Drift (TrackOrigin.literalClock p z) r y) :
    Detects y (Halts (Two.step p) (Two.stopped p) z) :=
  literal (Script.correct p z) s g

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
