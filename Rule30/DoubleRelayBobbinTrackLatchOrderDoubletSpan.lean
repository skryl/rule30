import Rule30.DoubleRelayBobbinTrackLatchOrderDoublet

/-! Each genuine doublet ends well before the next rank's first sample.
This holds for the full stream, even before removing any low commands. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur (heads)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
open Sparse (W Gain)
set_option Elab.async false
variable {P v : Word} {H : Prop} {a b c j : Nat}

abbrev D (P v : Word) := clock (table P) (Weave.input v)
abbrev M (P v : Word) (i : Nat) := W P v (i/2)
abbrev V (P : Word) (i : Nat) := U P (i/2)

theorem bound (P v : Word) (j : Nat) :
    T P v false (j/2)≤D P v j ∧ D P v j≤T P v false (j/2)+4*V P j := by
  change T P v false (j/2)≤T P v false (j/2)+4*V P j*(j%2) ∧
    T P v false (j/2)+4*V P j*(j%2)≤_
  have : j%2=0 ∨ j%2=1 := by omega
  rcases this with z|z <;> rw [z] <;> omega

theorem first (P v : Word) (j : Nat) : D P v (2*j)=T P v false j := by
  unfold D clock offset
  rw [Nat.mul_div_cancel_left _ (by decide),Nat.mul_mod_right,Nat.mul_zero,Nat.add_zero]
  rfl

theorem second (P v : Word) (j : Nat) :
    D P v (2*j+1)=T P v false j+4*U P j := by
  unfold D clock offset
  rw [show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega,Nat.mul_one]
  rfl

theorem apart (h : Emitter P v H) (d : a<b) :
    D P v a+4*V P a≤D P v b := by
  by_cases q : a/2=b/2
  · have m : b=2*(a/2)+1 := by omega
    have t : D P v a=T P v false (a/2) := by
      have f := first P v (a/2)
      rw [show 2*(a/2)=a by omega] at f
      exact f
    rw [t,m,second]
    exact Nat.le_refl _
  have m := (bound P v a).2
  have t := (bound P v b).1
  have g := Miss.contains h false (Nat.le_refl (a/2)) (show a/2<b/2 by omega)
  change V P a*(F P v (a/2)+21)≤_ at g
  rw [Nat.mul_add] at g
  have : 0<V P a := positive _ _
  omega

theorem span (h : Emitter P v H) (d : a≤b) :
    let x := D P v b-D P v a
    M P v a≤M P v b ∧ x≤2*M P v b+8*V P b ∧
      ((M P v a=M P v b ∧ x≤8*V P b) ∨ M P v b≤2*x+8*V P a) := by
  have f := Sparse.segment h false (show a/2≤b/2 by omega)
  have g := bound P v a
  have k := bound P v b
  unfold Sparse.Segment at f
  dsimp only [M,V] at *
  omega

theorem outside (h : Emitter P v H) (n : ¬H) (d : a<b) (e : b<c) :
    let x := D P v b-D P v a
    let y := D P v c-D P v b
    x≤10*y ∨ 3*2^30*y≤x := by
  have s := span h (Nat.le_of_lt d)
  have t := span h (Nat.le_of_lt e)
  have f := apart h e
  have z : 2^36*V P c≤M P v c := Sparse.size h n _
  have p : V P a≤V P b := Miss.larger P (by omega)
  dsimp only at *
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
