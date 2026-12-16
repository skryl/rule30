import Rule30.TrackStackSeed

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

structure Stride (L : Line) (c F : Nat) : Prop where
  gap : 2≤F
  slots : ∀t,c≤t → (L t ↔ F∣t-c)

variable {u : Word} {L : Line} {c F a t j : Nat}

theorem stride (h : Regular L u j c) (e : 2^j∣epoch u+c) (v : 0<j) :
    Stride L c (2^j) := by
  refine ⟨Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤j by omega),?_⟩
  intro t w
  rw [h t w,show t-c=(epoch u+t)-(epoch u+c) by omega]
  refine ⟨fun p => Nat.dvd_sub p e,?_⟩
  intro y
  have q := Nat.dvd_add y e
  rw [Nat.sub_add_cancel (by omega)] at q;exact q

theorem Stride.again (g : Stride L c F) (w : c≤a) (x : F∣a-c) :
    First L (a+1) (a+F) := by
  have := g.gap
  refine ⟨by omega,(g.slots _ (by omega)).mpr ?_,?_⟩
  · rw [show a+F-c=a-c+F by omega]
    exact Nat.dvd_add x (Nat.dvd_refl _)
  intro i k b z
  have p := Nat.dvd_sub ((g.slots i (by omega)).mp z) x
  have := Nat.le_of_dvd (show 0<i-c-(a-c) by omega) p;omega

theorem Stride.nth (g : Stride L c F) (w : c≤a) (x : F∣a-c) (n : Nat) :
    Count L a n (a+F*n) := by
  induction n with
  | zero => simpa using (Count.zero (L:=L) (a:=a))
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine .next ih (g.again (by omega) ?_)
    rw [show a+F*n-c=a-c+F*n by omega]
    exact Nat.dvd_add x (Nat.dvd_mul_right _ _)

theorem Stride.base (g : Stride L c F) (n : Nat) : Count L c n (c+F*n) :=
  g.nth (Nat.le_refl _) (by simp) n

theorem Stride.divided (g : Stride L c F) : Stride (divide L c) c (F*8) := by
  have z := g.gap
  refine ⟨by omega,?_⟩
  intro t w
  constructor
  · rintro ⟨n,y⟩
    rw [y.unique (g.base _),Nat.add_sub_cancel_left,←Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  rintro ⟨n,y⟩
  rw [Nat.mul_assoc] at y
  exact ⟨n,by rw [show t=c+F*(8*n) by omega];exact g.base _⟩

end Rule30.TrackStack
