import Rule30.CompassRingTrial

/-!
One external cursor replaces the stored survivor band. Its fixed
origin is the launch point of the append phase. The cursor moves
one site per ordinary tick, reversing at two observed events and
returning to that origin. It does not modify a Rule 30 cell.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle

/-- Cursor coordinate in physical sites, with both turning durations
and the elapsed time measured in ordinary Rule 30 ticks. -/
def position (a b t : Nat) : Int :=
  if t≤a then t else
  if t≤a+b then (a:Int)-↑(t-a) else (a:Int)-↑b+↑(t-(a+b))

theorem origin (a b : Nat) : position a b 0=0 := by simp [position]

theorem velocity (a b t : Nat) :
    position a b (t+1)=position a b t+(if a≤t ∧ t<a+b then -1 else 1) := by
  unfold position
  (repeat' split) <;> omega

theorem turns (a b : Nat) :
    position a b a=a ∧ position a b (a+b)=(a:Int)-b := by
  unfold position
  (repeat' split) <;> omega

/-- First physical return after the second reversal. The observer
gets a and b as intervals of actual first-clearance sequences.
A strobe consists of 32 ordinary ticks. -/
def Dock (a b c : Nat) : Prop :=
  0<c ∧ position (32*a) (32*b) (32*(a+b+c))=0 ∧
    ∀ i, i<32*c → position (32*a) (32*b) (32*(a+b)+i)<0

theorem first (a b c : Nat) : Dock a b c ↔ 0<c ∧ a+c=b := by
  constructor
  · rintro ⟨u,e,_⟩
    unfold position at e
    (repeat' split at e) <;> omega
  rintro ⟨u,e⟩
  refine ⟨u,?_,?_⟩
  · unfold position
    (repeat' split) <;> omega
  intro i hi
  unfold position
  (repeat' split) <;> omega

theorem elapsed {a b c : Nat} (g : Dock a b c) : a+b+c=2*b := by
  have := (first ..).mp g
  omega

theorem dock {a b : Nat} (u : a<b) : Dock a b (b-a) :=
  (first ..).mpr ⟨by omega,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Shuttle
