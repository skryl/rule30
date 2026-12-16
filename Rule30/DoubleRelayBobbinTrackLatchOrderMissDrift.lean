import Rule30.DoubleRelayBobbinTrackLatchOrderMissBounds

/-! A detector for lossy pulse trains with an independently chosen
measurement scale at each comparison. Start anywhere. Three successive
retained timestamps may span up to six real command intervals. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (gap)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

variable {r y x : Nat → Nat}

structure Span (r : Nat → Nat) : Prop where
  up (i : Nat) : r i<r (i+1)
  short (i : Nat) : r (i+2)≤r i+6

def Hit (y : Nat → Nat) (i : Nat) : Prop :=
  2^20*y (i+1)<y i ∧ y i<2^38*y (i+1)

def Close (b u w : Nat) := b*u≤w ∧ w≤2*(b*u)

def Drift (x r y : Nat → Nat) := ∀i,∃a b : Nat,0<a ∧ 0<b ∧
  Close b (x (r (i+1))-x (r i)) (a*y i) ∧
  Close b (x (r (i+1+1))-x (r (i+1))) (a*y (i+1))

theorem measured (x r : Nat → Nat) : Drift x r (fun i => x (r (i+1))-x (r i)) := by
  intro i
  refine ⟨1,1,by decide,by decide,?_,?_⟩ <;> simp only [Close,Nat.one_mul] <;> omega

theorem affine {c : Nat} (z : 0<c) (t : Nat)
    (g : Drift (fun k => t+c*x k) r y) : Drift x r y := by
  intro i
  obtain ⟨a,b,k,v,s,d⟩ := g i
  rw [Nat.add_sub_add_left,←Nat.mul_sub,Close,←Nat.mul_assoc b] at s d
  exact ⟨a,b*c,k,Nat.mul_pos v z,s,d⟩

private theorem rescale {i a : Nat} (d : 0<a) :
    Hit y i ↔ 2^20*(a*y (i+1))<a*y i ∧ a*y i<2^38*(a*y (i+1)) := by
  rw [Hit,Nat.mul_left_comm (2^20) a,Nat.mul_left_comm (2^38) a,
      Nat.mul_lt_mul_left d,Nat.mul_lt_mul_left d]

theorem sound (h : Emitter P v H) (s : Span r) (g : Drift (T P v l) r y)
    {i : Nat} (d : Hit y i) : H := by
  apply Classical.byContradiction
  intro n
  obtain ⟨a,b,p,q,w,z⟩ := g i
  rw [rescale p] at d
  unfold Close at w z
  rcases outside h n l (s.up i) (s.up (i+1)) (s.short i) with u|u
  · have e := Nat.mul_le_mul_left b u
    rw [Nat.mul_left_comm b 4] at e
    omega
  have e := Nat.mul_le_mul_left b u
  rw [Nat.mul_left_comm b (2^39)] at e
  omega

theorem fires (h : Emitter P v H) (s : Span r) (g : Drift (T P v l) r y)
    {i : Nat} (k : r i≤j) (d : j<r (i+1)) (f : F P v j=2513169809409) : Hit y i := by
  obtain ⟨a,b,p,q,w,z⟩ := g i
  rw [rescale p]
  unfold Close at w z
  obtain ⟨u,v⟩ := middle h l k d (s.up (i+1)) (s.short i) f
  have m := Nat.mul_lt_mul_of_pos_left u q
  have n := Nat.mul_lt_mul_of_pos_left v q
  rw [Nat.mul_left_comm b (2^21)] at m
  rw [Nat.mul_left_comm b (2^37)] at n
  omega

theorem Span.lower (s : Span r) (m i : Nat) : r m+i≤r (m+i) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have z := s.up (m+i)
    rw [←Nat.add_assoc m]
    omega

theorem covers {m n : Nat} (d : r m≤j) (e : j<r (m+n)) :
    ∃i,m≤i ∧ i<m+n ∧ r i≤j ∧ j<r (i+1) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_le d e)
  | succ n ih =>
    by_cases t : j<r (m+n)
    · obtain ⟨i,a,b,u,v⟩ := ih t
      exact ⟨i,a,by omega,u,v⟩
    exact ⟨m+n,by omega,by omega,Nat.le_of_not_gt t,e⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
