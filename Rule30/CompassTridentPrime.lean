import Rule30.CompassTridentLane

/-!
The original preparation walker sees exactly the same west and east
steps on the rear lane. Its velocities and first return are unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open ForwardBounce (Desk coast)
open ForwardLocal (Steps ride Home now)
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

variable {d i : Nat} {a b : Desk} {s t : Trestle.Bank} {v w : Bank}
  {bit : Option Bool} {x y : Int}

theorem Sync.sound (h : Sync s v) (f : Trestle.Sound d a s bit b t x y) :
    ∃ w, Sound d a v bit b w x y ∧ Sync t w := by
  cases f with
  | one f k =>
    obtain ⟨_,u,g⟩ := h.step f
    exact ⟨_,.one u k,g⟩
  | zero f k q j =>
    obtain ⟨_,u,g⟩ := h.step f
    obtain ⟨_,z,m⟩ := g.step q
    exact ⟨_,.zero u k z j,m⟩
  | empty f k q j =>
    obtain ⟨_,u,g⟩ := h.step f
    obtain ⟨_,z,m⟩ := g.step q
    exact ⟨_,.empty u k z j,m⟩

theorem Sync.sound' (h : Sync s v) (f : Sound d a v bit b w x y) :
    ∃ t, Trestle.Sound d a s bit b t x y ∧ Sync t w := by
  cases f with
  | one f k =>
    obtain ⟨_,u,g⟩ := h.step' f
    exact ⟨_,.one u k,g⟩
  | zero f k q j =>
    obtain ⟨_,u,g⟩ := h.step' f
    obtain ⟨_,z,m⟩ := g.step' q
    exact ⟨_,.zero u k z j,m⟩
  | empty f k q j =>
    obtain ⟨_,u,g⟩ := h.step' f
    obtain ⟨_,z,m⟩ := g.step' q
    exact ⟨_,.empty u k z j,m⟩

theorem Sync.load (h : Sync s v) (f : Trestle.Load d a s b t x y) :
    ∃ w, Load d a v b w x y := by
  induction f generalizing v with
  | last f =>
    obtain ⟨_,u,_⟩ := h.sound f
    exact ⟨_,.last u⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := h.sound f
    obtain ⟨_,z⟩ := ih g
    exact ⟨_,.step u z⟩

theorem Sync.load' (h : Sync s v) (f : Load d a v b w x y) :
    ∃ t, Trestle.Load d a s b t x y := by
  induction f generalizing s with
  | last f =>
    obtain ⟨_,u,_⟩ := h.sound' f
    exact ⟨_,.last u⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := h.sound' f
    obtain ⟨_,z⟩ := ih g
    exact ⟨_,.step u z⟩

theorem Sync.prime (h : Sync s v) : Prime d a v i ↔ Trestle.Prime d a s i := by
  constructor
  · rintro ⟨_,_,_,_,u,g,k⟩
    obtain ⟨_,j⟩ := h.load' g
    exact ⟨_,_,_,_,u,j,k⟩
  rintro ⟨_,_,_,_,u,g,k⟩
  obtain ⟨_,j⟩ := h.load g
  exact ⟨_,_,_,_,u,j,k⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
