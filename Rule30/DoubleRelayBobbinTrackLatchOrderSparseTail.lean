import Rule30.DoubleRelayBobbinTrackLatchOrderSparseSpan

/-! One timestamp before the last terminal write and two more in its
short tail suffice. The earlier timestamp may be arbitrarily old. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

theorem short (w : F P v j=2513169809409) :
    W P v j≤262144*U P j := by
  let x : CTS.Config (table P) := iterateSource CTS.next (initial P v) j
  change factor x=2513169809409 at w
  have d : x.tape.length≤6 := by
    unfold factor at w
    split at w
    · rcases arm P x.phase with y|y
      · rw [y,Nat.mul_zero] at w;contradiction
      apply Nat.le_of_not_gt
      intro e
      have p := Nat.mul_le_mul
        (show 2^21≤2^(3*x.tape.length) from Nat.pow_le_pow_right (by decide) (by omega)) y
      omega
    contradiction
  rw [W,mass,Nat.mul_comm 262144]
  exact Nat.mul_le_mul_left _ (show 2^(3*x.tape.length)≤2^18 from
    Nat.pow_le_pow_right (by decide) (by omega))

theorem middle (h : Emitter P v H) (l : Bool) (k : a≤j) (d : j<b) (e : b<c)
    (m : j+4≤c) (u : c≤j+6) (w : F P v j=2513169809409) :
    let x := T P v l b-T P v l a
    let y := T P v l c-T P v l b
    2^21*y<x ∧ x<2^31*y := by
  have f := (segment h l k).2.1
  have r := short w
  have q : 3<F P v j := by omega
  have z := Miss.cheap h l (show j+1≤b from d) (fun i h₁ h₂ =>
      Nat.le_of_eq (Miss.window P v q h₁ (by omega)))
  have g := Miss.far P (show b≤j+6 by omega)
  have t : T P v l (j+1)-T P v l j=U P j*(F P v j+extra l) := duration h l j
  rw [w,Nat.mul_add] at t
  have a1 := Nat.mul_le_mul_left (U P j) (show extra l≤21 by cases l <;> decide)
  have a2 := later P v l k
  have a3 := later P v l (show j+1≤b from d)
  have a4 := (Miss.following h l d e u q).2
  have last := Miss.contains h l (show b≤c-1 by omega) (show c-1<c by omega)
  rw [Miss.window P v q (by omega) (by omega),Nat.mul_add] at last
  have a5 := Miss.larger P (show j+3≤c-1 by omega)
  have a6 : U P (j+3)=U P j*512 := by unfold U;rw [scaled,scaled,scaled];omega
  dsimp only
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
