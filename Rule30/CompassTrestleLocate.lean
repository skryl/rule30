import Rule30.CompassTrestleMotion

/-!
The pair moves west through 01. The hand and spare move at different
speeds. At each collision the roles change with no change of site.
This discards exactly the powers too short to contain the west lag.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open ForwardDelay (view)
open ForwardLocal (Locate)

inductive Seek : Row → Bank → Nat → Row → Bank → Bool → Prop
  | right {x z} : x 0=false → Seek x z 0 x z false
  | left {x z} : x 0=true → x (-1)=true → Seek x z 0 x z true
  | step {x z k y v l} : x 0=true → x (-1)=false →
      Seek (view x 1 (-2)) (west z) k y v l → Seek x z (k+1) y v l

variable {x y y' : Row} {l l' : Bool} {z v v' : Bank} {h i j m n d k : Nat}

theorem Seek.unique (a : Seek x z m y v l) (b : Seek x z n y' v' l') :
    m=n ∧ y=y' ∧ v=v' ∧ l=l' := by
  induction a generalizing n y' v' l' with
  | right a | left a _ => cases b <;> simp_all
  | step a c _ ih =>
    cases b with
    | right u | left _ u => simp_all
    | step _ _ b =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem seek (a : Locate i x h y l) (b : i<period d j) (c : j≤k)
    (e : h<period d k) :
    ∃ r, r≤k ∧ h<period d r ∧
      Seek x (home d j i) (h-i) y (home d r h) l := by
  induction a generalizing j with
  | right u => exact ⟨j,c,b,by rw [Nat.sub_self];exact .right u⟩
  | left u m => exact ⟨j,c,b,by rw [Nat.sub_self];exact .left u m⟩
  | @go i x h y l u f a ih =>
    have g := a.count
    obtain ⟨s,_,p,q,m⟩ := carry b (Nat.lt_of_le_of_lt g e) c
    obtain ⟨r,A,B,C⟩ := ih q p e
    refine ⟨r,A,B,?_⟩
    rw [show h-i=h-(i+1)+1 by omega]
    exact .step u f (by rw [m];exact C)

end Rule30.Rotor.Front.Pair.Compass.Trestle
