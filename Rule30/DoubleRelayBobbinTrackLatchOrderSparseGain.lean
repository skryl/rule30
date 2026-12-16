import Rule30.DoubleRelayBobbinTrackLatchOrderSparseTail
import Rule30.DoubleRelayBobbinTrackLatchMissing

/-! Compare time since startup against the latest gap. The observer
stores the first timestamp and its most recent timestamp. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

variable {r x y : Nat → Nat}

def Hit (y : Nat → Nat) (i : Nat) :=
  2^20*(y (i+1)-y i)<y i-y 0 ∧ y i-y 0<2^32*(y (i+1)-y i)

def Gain (x r y : Nat → Nat) :=
  ∃a b : Nat,0<a ∧ 0<b ∧ ∀i j,i≤j →
    Miss.Close b (x (r j)-x (r i)) (a*(y j-y i))

theorem exact (x r : Nat → Nat) : Gain x r (fun i => x (r i)) := by
  refine ⟨1,1,by decide,by decide,?_⟩
  intro i j _
  simp only [Miss.Close,Nat.one_mul]
  omega

theorem affine {c : Nat} (z : 0<c) (t : Nat)
    (g : Gain (fun k => t+c*x k) r y) : Gain x r y := by
  obtain ⟨a,b,k,v,f⟩ := g
  refine ⟨a,b*c,k,Nat.mul_pos v z,?_⟩
  intro i j l
  have w := f i j l
  rw [Nat.add_sub_add_left,←Nat.mul_sub,Miss.Close,←Nat.mul_assoc b] at w
  exact w

theorem rescale {i a : Nat} (d : 0<a) :
    Hit y i ↔ 2^20*(a*(y (i+1)-y i))<a*(y i-y 0) ∧
    a*(y i-y 0)<2^32*(a*(y (i+1)-y i)) := by
  rw [Hit,Nat.mul_left_comm (2^20) a,Nat.mul_left_comm (2^32) a,
      Nat.mul_lt_mul_left d,Nat.mul_lt_mul_left d]

theorem sound (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (g : Gain (T P v l) r y)
    {i : Nat} (d : Hit y i) : H := by
  apply Classical.byContradiction
  intro n
  have k : 0<i := by
    by_cases t : i=0
    · rw [Hit,t] at d
      omega
    omega
  have t := Missing.ordered s 1 i k
  have m := s 0
  obtain ⟨a,b,p,q,f⟩ := g
  have w := f 0 i (Nat.zero_le _)
  have z := f i (i+1) (Nat.le_succ _)
  rw [rescale p] at d
  unfold Miss.Close at w z
  rcases outside h n l (Nat.lt_of_lt_of_le m t) (s i) with u|u
  · have e := Nat.mul_le_mul_left b u
    rw [Nat.mul_left_comm b 12] at e
    omega
  have e := Nat.mul_le_mul_left b u
  rw [Nat.mul_left_comm b (2^33)] at e
  omega

theorem fires (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (g : Gain (T P v l) r y)
    {i : Nat} (k : r 0≤j) (d : j<r i) (m : j+4≤r (i+1)) (u : r (i+1)≤j+6)
    (w : F P v j=2513169809409) : Hit y i := by
  obtain ⟨a,b,p,q,f⟩ := g
  have x := f 0 i (Nat.zero_le _)
  have z := f i (i+1) (Nat.le_succ _)
  rw [rescale p]
  unfold Miss.Close at x z
  obtain ⟨l1,l2⟩ := middle h l k d (s i) m u w
  have h1 := Nat.mul_lt_mul_of_pos_left l1 q
  have h2 := Nat.mul_lt_mul_of_pos_left l2 q
  rw [Nat.mul_left_comm b (2^21)] at h1
  rw [Nat.mul_left_comm b (2^31)] at h2
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Sparse
