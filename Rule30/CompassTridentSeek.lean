import Rule30.CompassTridentDrive

/-!
Westward pursuit on 01. The first return of X doubles the stored
power and switches Y's velocity. Later returns use that same velocity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open ForwardDelay (view)

inductive Seek : Row → Bank → Nat → Row → Bank → Bool → Prop
  | right {x z} : x 0=false → Seek x z 0 x z false
  | left {x z} : x 0=true → x (-1)=true → Seek x z 0 x z true
  | step {x z k y v l} : x 0=true → x (-1)=false →
      Seek (view x 1 (-2)) (west z) k y v l → Seek x z (k+1) y v l

variable {x y y' : Row} {l l' : Bool} {z v v' : Bank} {m n : Nat}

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

variable {s t : Trestle.Bank}

theorem Fresh.west (f : Fresh s) : Fresh (Trestle.west s) := by
  simp only [Fresh,Trestle.west] at *
  split <;> simp only <;> omega

theorem transferWest (f : Fresh s) (b : Bool) :
    ∃ c, west (startAt s b)=startAt (Trestle.west s) c := by
  simp only [Fresh] at f
  by_cases h : s.hand+1=s.inwards
  · refine ⟨true,?_⟩
    have r : s.inwards-s.hand-1=0 := by omega
    cases b <;> simp [west,startAt,Trestle.west,h,r] <;> omega
  refine ⟨b,?_⟩
  have r : s.inwards-s.hand-1≠0 := by omega
  cases b <;> simp [west,startAt,Trestle.west,h,r] <;> omega

theorem transferSeek (f : Fresh s) (a : Trestle.Seek x s m y t l) (b : Bool) :
    Fresh t ∧ ∃ c, Seek x (startAt s b) m y (startAt t c) l := by
  induction a generalizing b with
  | right h => exact ⟨f,b,.right h⟩
  | left h u => exact ⟨f,b,.left h u⟩
  | step h u _ ih =>
    obtain ⟨c,v⟩ := transferWest f b
    obtain ⟨k,d,m⟩ := ih f.west c
    exact ⟨k,d,.step h u (by rw [v];exact m)⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
