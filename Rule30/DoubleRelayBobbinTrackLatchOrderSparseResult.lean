import Rule30.DoubleRelayBobbinTrackLatchOrderSparseBurst

/-! One survivor from every three emissions is only needed intermittently.
Outside the useful bursts, arbitrary deletion is safe. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

variable {r x y : Nat → Nat}

theorem adjacent (m : ∀i,x (r i)≤x (r (i+1))) (p : ∀i,y i≤y (i+1))
    (g : Accurate 2 (fun i => x (r i)) (TrackClock.gap y) 0) : Gain x r y := by
  obtain ⟨a,b,c,d,f⟩ := g
  refine ⟨a,b,c,d,?_⟩
  intro i j u
  induction u with
  | refl => simp [Miss.Close]
  | @step k _ ih =>
    have v := f k
    simp only [Nat.zero_add,TrackClock.gap] at v
    have e : ∀q h : Nat,q≤h → y q≤y h := by
      intro q h t
      induction t with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (p _)
    have w : ∀q h : Nat,q≤h → x (r q)≤x (r h) := by
      intro q h t
      induction t with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (m _)
    rename_i t
    have z := w _ _ t
    have t1 := e _ _ t
    have t2 := p k
    have t3 := m k
    change Miss.Close b (x (r (k+1))-x (r i)) (a*(y (k+1)-y i))
    rw [show x (r (k+1))-x (r i)=(x (r k)-x (r i))+(x (r (k+1))-x (r k)) by omega,
        show y (k+1)-y i=(y k-y i)+(y (k+1)-y k) by omega,Nat.mul_add a,Miss.Close,
        Nat.mul_add b]
    unfold Miss.Close at ih
    omega

def Service (r : Nat → Nat) := ∀t,∃m,t≤m ∧ Burst r m

def Detects (y : Nat → Nat) (H : Prop) :=
  ((∃i,Hit y i) → H) ∧ (H → ∀t,∃i,t≤i ∧ Hit y i)

theorem detects (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (g : Gain (T P v l) r y)
    (p : Service r) : Detects y H := by
  constructor
  · rintro ⟨_,u⟩;exact sound h s g u
  intro z t
  obtain ⟨u,k⟩ := burst h s g z
  obtain ⟨m,d,b⟩ := p (t+u)
  obtain ⟨i,e,_,w⟩ := k m (by omega) b
  exact ⟨i,by omega,w⟩

theorem literal (h : Emitter P v H)
    (g : Gain (TrackOrigin.dates (table P) (Weave.input v)) r y) :
    Gain (T P v false) r y := by
  have m : ∀ k,line (table P) (Weave.input v) k≠[] := h.ongoing
  have w : TrackOrigin.dates (table P) (Weave.input v) =
      fun k => TrackOrigin.age (table P) (Weave.input v) +
      2^((Weave.input v).length+1)*T P v false k :=
    funext fun k => TrackOrigin.date (m k)
  rw [w] at g
  exact affine (Nat.two_pow_pos _) _ g

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))

theorem fixed (s : ∀i,r i<r (i+1)) (g : Gain (T Fixed.P (Fixed.word p z) l) r y)
    (q : Service r) : Detects y (Halts (Two.step p) (Two.stopped p) z) :=
  detects (Fixed.correct p z) s g q

theorem script (s : ∀i,r i<r (i+1)) (g : Gain (T Script.P (Script.word p z) l) r y)
    (q : Service r) : Detects y (Halts (Two.step p) (Two.stopped p) z) :=
  detects (Script.correct p z) s g q

theorem separate (s : ∀i,r i<r (i+1)) (g : Gain (TrackOrigin.literalClock p z) r y)
    (q : Service r) : Detects y (Halts (Two.step p) (Two.stopped p) z) :=
  detects (Script.correct p z) s (literal (Script.correct p z) g) q

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
