import Rule30.DoubleRelayBobbinTrackLatchOrderMiss

/-! With three retained timestamps spanning at most six commands,
the ratio of the two intervals separates productive live writes from
the short write at offset 34. Work in exact units first. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (gap)
set_option Elab.async false
variable {P v : Word} {H : Prop} {l : Bool} {a b c j : Nat}

def Small (x z : Nat) := x≤4*z
def Large (x z : Nat) := 2^39*z≤x
def Middle (x z : Nat) := 2^21*z<x ∧ x<2^37*z

theorem small (h : Emitter P v H) (l : Bool) (d : a<b) (e : b<c)
    (z : ∀i,a≤i → i<b → F P v i≤3) :
    Small (T P v l b-T P v l a) (T P v l c-T P v l b) := by
  have f := cheap h l (Nat.le_of_lt d) z
  have g := contains h l (Nat.le_refl _) e
  have m := Nat.le_mul_of_pos_right (U P b) (show 0<F P v b+extra l from
      Nat.lt_of_lt_of_le (base _) (Nat.le_add_right _ _))
  unfold Small
  omega

theorem following (h : Emitter P v H) (l : Bool) (d : j<b) (e : b<c)
    (u : c≤j+6) (q : 3<F P v j) :
    24*U P j≤T P v l c-T P v l b ∧ T P v l c-T P v l b<2^20*U P j := by
  have f := cheap h l (Nat.le_of_lt e) (fun i l r =>
    Nat.le_of_eq (window P v q (by omega) (by omega)))
  have g := contains h l (Nat.le_refl _) e
  rw [window P v q d (by omega),Nat.mul_add] at g
  have k : U P (j+1)=U P j*8 := scaled _ _
  have n := larger P (show j+1≤b from d)
  have y := far P u
  omega

theorem outside (h : Emitter P v H) (n : ¬H) (l : Bool) (d : a<b) (e : b<c)
    (u : c≤a+6) :
    Small (T P v l b-T P v l a) (T P v l c-T P v l b) ∨
    Large (T P v l b-T P v l a) (T P v l c-T P v l b) := by
  by_cases w : ∃j,a≤j ∧ j<b ∧ 3<F P v j
  · obtain ⟨j,k,m,q⟩ := w
    have z : 2^59≤F P v j := ((forbidden h n j).resolve_left (Nat.not_le_of_gt q)).1
    have g := contains h l k m
    have f := (following h l m e (by omega) q).2
    have t := Nat.mul_le_mul_left (U P j) (show 2^59≤F P v j+extra l by omega)
    right
    unfold Large
    omega
  left
  exact small h l d e (fun i p s => Nat.le_of_not_gt (fun z => w ⟨i,p,s,z⟩))

theorem middle (h : Emitter P v H) (l : Bool) (k : a≤j) (d : j<b) (e : b<c)
    (u : c≤a+6) (w : F P v j=2513169809409) :
    Middle (T P v l b-T P v l a) (T P v l c-T P v l b) := by
  have q : 3<F P v j := by omega
  have f := following h l d e (by omega) q
  have r := cheap h l k (fun i l m => Nat.le_of_not_gt (fun t =>
      (Nat.ne_of_gt q) (window P v t m (by omega))))
  have z := cheap h l (show j+1≤b from d) (fun i l m =>
      Nat.le_of_eq (window P v q l (by omega)))
  have g := far P (show b≤j+6 by omega)
  have t : T P v l (j+1)-T P v l j=U P j*(F P v j+extra l) := duration h l j
  rw [w,Nat.mul_add] at t
  have a1 := Nat.mul_le_mul_left (U P j) (show extra l≤21 by cases l <;> decide)
  have a2 := later P v l k
  have a3 := later P v l (show j+1≤b from d)
  unfold Middle
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Miss
