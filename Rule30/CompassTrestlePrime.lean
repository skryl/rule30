import Rule30.CompassTrestleRead

/-!
The rear measurement steers the original walker. The two velocity
intervals in each ride coincide with the west and east ticks of Run.
No distinct measurement of either interval is used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open ForwardBounce (Desk coast)
open ForwardLocal (Fast Steps ride Home now)
open Queue (budget)

inductive Sound (d : Nat) : Desk → Bank → Option Bool → Desk → Bank → Int → Int → Prop
  | one {a b v w x y} : Step d a v b w 1 → ride d 43 112 a b x y →
      Sound d a v (some true) b w x y
  | zero {a b c v w z x y t} : Step d a v b w 2 → ride d 43 112 a b x t →
      Step d b w c z 1 → ride d 43 84 b c t y → Sound d a v (some false) c z x y
  | empty {a b c v w z x y t} : Step d a v b w 2 → ride d 43 112 a b x t →
      Step d b w c z 4 → ride d 43 84 b c t y → Sound d a v none c z x y

inductive Load (d : Nat) : Desk → Bank → Desk → Bank → Int → Int → Prop
  | last {a b v w x y} : Sound d a v none b w x y → Load d a v b w x y
  | step {a b c v w z x y t h} : Sound d a v (some h) b w x t →
      Load d b w c z t y → Load d a v c z x y

def Prime (d : Nat) (a : Desk) (v : Bank) (t : Nat) :=
  ∃ x b w y, Steps (-128) 0 (budget d 1) x ∧ Load d a v b w x y ∧
    Home 43 (now d b) y (now d (coast d a t))

variable {O d t : Nat} {a b : Desk} {v w : Bank} {Ready : Desk → Prop}
  {bit : Option Bool} {x y : Int}

theorem Armed.sound (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : Sound d a v bit b w x y) :
    ForwardLocal.Sound d a bit b x y ∧ Armed O d Ready b w := by
  cases f with
  | one f h =>
    obtain ⟨u,g⟩ := r.advance s f
    exact ⟨.one u h,g⟩
  | zero f h q j =>
    obtain ⟨u,g⟩ := r.advance s f
    obtain ⟨z,k⟩ := g.advance s q
    exact ⟨.zero u h z j,k⟩
  | empty f h q j =>
    obtain ⟨u,g⟩ := r.advance s f
    obtain ⟨z,k⟩ := g.advance s q
    exact ⟨.empty u h z j,k⟩

theorem Armed.loadSound (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : ForwardLocal.Sound d a bit b x y) :
    ∃ w, Sound d a v bit b w x y ∧ Armed O d Ready b w := by
  cases f with
  | one f h =>
    obtain ⟨_,u,g⟩ := r.lift s f
    exact ⟨_,.one u h,g⟩
  | zero f h q j =>
    obtain ⟨_,u,g⟩ := r.lift s f
    obtain ⟨_,z,k⟩ := g.lift s q
    exact ⟨_,.zero u h z j,k⟩
  | empty f h q j =>
    obtain ⟨_,u,g⟩ := r.lift s f
    obtain ⟨_,z,k⟩ := g.lift s q
    exact ⟨_,.empty u h z j,k⟩

theorem Armed.loading (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : Load d a v b w x y) : ForwardLocal.Load d a b x y := by
  induction f with
  | last f => exact .last (r.sound s f).1
  | step f _ ih =>
    obtain ⟨u,g⟩ := r.sound s f
    exact .step u (ih g)

theorem Armed.primer (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : ForwardLocal.Load d a b x y) : ∃ w, Load d a v b w x y := by
  induction f generalizing v with
  | last f =>
    obtain ⟨_,u,_⟩ := r.loadSound s f
    exact ⟨_,.last u⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := r.loadSound s f
    obtain ⟨_,z⟩ := ih g
    exact ⟨_,.step u z⟩

theorem Armed.prime (s : Fast O d Ready) (r : Armed O d Ready a v) :
    Prime d a v t ↔ ForwardLocal.Prime d a t := by
  constructor
  · rintro ⟨_,_,_,_,h,g,k⟩
    exact ⟨_,_,_,h,r.loading s g,k⟩
  rintro ⟨_,_,_,h,g,k⟩
  obtain ⟨_,u⟩ := r.primer s g
  exact ⟨_,_,_,_,h,u,k⟩

end Rule30.Rotor.Front.Pair.Compass.Trestle
