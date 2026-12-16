import Rule30.DoubleRelayBobbinTrackLatchOrderDoubletSpan

/-! Once any first genuine date has been retained, store only the
elapsed time and the latest interval. The observer does not group
repeats, identify commands, decode bits or know which pulses were lost. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur (heads)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
open Sparse (W Gain)
set_option Elab.async false
variable {P v : Word} {H : Prop} {a b c j : Nat}

variable {r y : Nat → Nat}

def Hit (y : Nat → Nat) (i : Nat) :=
  2^13*(y (i+1)-y i)<y i-y 0 ∧ y i-y 0<3*2^29*(y (i+1)-y i)

theorem rescale {i a : Nat} (d : 0<a) :
    Hit y i ↔ 2^13*(a*(y (i+1)-y i))<a*(y i-y 0) ∧
    a*(y i-y 0)<3*2^29*(a*(y (i+1)-y i)) := by
  rw [Hit,Nat.mul_left_comm (2^13) a,Nat.mul_left_comm (3*2^29) a,
      Nat.mul_lt_mul_left d,Nat.mul_lt_mul_left d]

theorem sound (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (g : Gain (D P v) r y)
    {i : Nat} (d : Hit y i) : H := by
  apply Classical.byContradiction
  intro n
  have k : 0<i := by
    by_cases t : i=0
    · rw [Hit,t] at d;omega
    omega
  have t := Missing.ordered s 1 i k
  have m := s 0
  obtain ⟨a,b,p,q,f⟩ := g
  have w := f 0 i (Nat.zero_le _)
  have z := f i (i+1) (Nat.le_succ _)
  rw [rescale p] at d
  unfold Miss.Close at w z
  rcases outside h n (Nat.lt_of_lt_of_le m t) (s i) with u|u
  · have e := Nat.mul_le_mul_left b u
    rw [Nat.mul_left_comm b 10] at e
    omega
  have e := Nat.mul_le_mul_left b u
  rw [Nat.mul_left_comm b (3*2^30)] at e
  omega

def Short (P v : Word) (j : Nat) :=
  6≤(iterateSource CTS.next (initial P v) j).tape.length ∧
  (iterateSource CTS.next (initial P v) j).tape.length≤10

theorem ratio (h : Emitter P v H) (q : Short P v j) (k : a<2*j)
    (z : M P v a<W P v j) :
    let x := D P v (2*j)-D P v a
    let y := D P v (2*j+1)-D P v (2*j)
    2^14*y<x ∧ x<3*2^28*y := by
  have f := span h (Nat.le_of_lt k)
  have e : V P a≤U P j := Miss.larger P (by omega)
  have t : 0<U P j := positive _ _
  unfold Short at q
  have lo : U P j*2^18≤W P v j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hi : W P v j≤U P j*2^30 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show V P (2*j)=U P j by unfold V;rw [Nat.mul_div_cancel_left _ (by decide)],
      show M P v (2*j)=W P v j by unfold M;rw [Nat.mul_div_cancel_left _ (by decide)]] at f
  have m : D P v (2*j+1)-D P v (2*j)=4*U P j := by
    rw [second,first,Nat.add_sub_cancel_left]
  dsimp only
  omega

theorem fires (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (g : Gain (D P v) r y)
    {i : Nat} (q : Short P v j) (z : M P v (r 0)<W P v j)
    (d : r i=2*j) (e : r (i+1)=2*j+1) : Hit y i := by
  have k := Missing.ordered s 0 i (Nat.zero_le _)
  have u : r 0<2*j := by
    by_cases a : r 0=2*j
    · rw [a,M,Nat.mul_div_cancel_left _ (by decide)] at z
      omega
    omega
  obtain ⟨a,b,p,w,f⟩ := g
  have x := f 0 i (Nat.zero_le _)
  have y1 := f i (i+1) (Nat.le_succ _)
  rw [rescale p]
  rw [d] at x
  rw [d,e] at y1
  unfold Miss.Close at x y1
  obtain ⟨l1,l2⟩ := ratio h q u z
  have m1 := Nat.mul_lt_mul_of_pos_left l1 w
  have m2 := Nat.mul_lt_mul_of_pos_left l2 w
  rw [Nat.mul_left_comm b (2^14)] at m1
  rw [Nat.mul_left_comm b (3*2^28)] at m2
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
