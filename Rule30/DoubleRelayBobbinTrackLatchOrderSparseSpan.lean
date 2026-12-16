import Rule30.DoubleRelayBobbinTrackLatchOrderSparse

/-! Even arbitrary pulse loss cannot produce a middle-sized fall on
the infinite branch. No bound on the number of skipped commands. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

def Segment (s t u d : Nat) :=
  s≤t ∧ d≤2*t+4*u ∧ ((s=t ∧ d≤4*u) ∨ t≤2*d)

private theorem extend {s t w u x y : Nat} (z : Segment s t u x) (g : Pay t w u y) :
    Segment s w (u*8) (x+y) := by
  unfold Segment at *
  unfold Pay at g
  omega

theorem segment (h : Emitter P v H) (l : Bool) (d : a≤b) :
    Segment (W P v a) (W P v b) (U P b) (T P v l b-T P v l a) := by
  induction d with
  | refl => unfold Segment;omega
  | @step j d ih =>
    have m := later P v l d
    have n := later P v l (show j≤j+1 by omega)
    have z := extend ih (step h l j)
    rw [show T P v l (j+1)-T P v l a =
      (T P v l j-T P v l a)+(T P v l (j+1)-T P v l j) by omega, U,scaled]
    exact z

theorem size (h : Emitter P v H) (n : ¬H) (j : Nat) :
    2^36*U P j≤W P v j := by
  have l : 12≤(iterateSource CTS.next (initial P v) j).tape.length :=
    Nat.le_trans (Nat.mul_le_mul_left 6 (Width.ongoing h n j)) (guarded P v j).enough
  rw [W,mass,Nat.mul_comm (2^36)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem outside (h : Emitter P v H) (n : ¬H) (l : Bool) (d : a<b) (e : b<c) :
    let x := T P v l b-T P v l a
    let y := T P v l c-T P v l b
    x≤12*y ∨ 2^33*y≤x := by
  have s := segment h l (Nat.le_of_lt d)
  have t := segment h l (Nat.le_of_lt e)
  have f := Miss.contains h l (Nat.le_refl _) e
  have m := Nat.le_mul_of_pos_right (U P b) (show 0<F P v b+extra l from
    Nat.lt_of_lt_of_le (base _) (Nat.le_add_right _ _))
  have k := size h n c
  unfold Segment at s t
  dsimp only
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
