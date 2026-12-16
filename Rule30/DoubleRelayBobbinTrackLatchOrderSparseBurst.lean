import Rule30.DoubleRelayBobbinTrackLatchOrderSparseGain

/-! No false reports with arbitrary skipped dates. Any sufficiently
late burst of 41 dates at local stride at most three is decisive when
time is measured relative to the first received timestamp. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

variable {r y : Nat → Nat}

def Burst (r : Nat → Nat) (m : Nat) :=
  ∀i,m≤i → i<m+40 → r (i+1)≤r i+3

theorem lower (s : ∀i,r i<r (i+1)) (m n : Nat) : r m+n≤r (m+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have z := s (m+i)
    rw [←Nat.add_assoc m]
    omega

theorem burst (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (g : Gain (T P v l) r y) (z : H) :
    ∃t,∀m,t≤m → Burst r m → ∃i,m≤i ∧ i<m+40 ∧ Hit y i := by
  obtain ⟨j,k⟩ := h.stable z
  refine ⟨j+3,?_⟩
  intro m d e
  have f := lower s 0 m
  rw [Nat.zero_add] at f
  let n := (r m-j+2)/40
  let u := j+40*n+34
  have z1 : r m≤u+3 := by unfold u n;omega
  have z2 : u+3<r (m+40) := by have := lower s m 40;unfold u n;omega
  obtain ⟨i,b,c,t,v⟩ := Miss.covers z1 z2
  have w := e i b c
  have y := lower s 0 i
  rw [Nat.zero_add] at y
  refine ⟨i,b,c,fires h s g (j:=u) (by omega) (by omega) (by omega) (by omega) ?_⟩
  rw [F,show u=j+40*n+34 from rfl,Code.plus,(k n).1]
  exact (exact34 P).1

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
