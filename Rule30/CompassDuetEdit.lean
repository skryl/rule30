import Rule30.CompassDuetTest

/-!
In a comparison only, flip site three of a compiled row. The common
moving scan survives and the raw decision reverses. The short event
test now agrees with the other program, in both directions. No
claim is made about the edited row's later rank.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Ruler (frame)

def altered (b : Bool) (p : Program) (x : Nat) :=
  Turn.flip ((device b).row (entry p (2*x))) 3

theorem isolated {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) (b : Bool) :
    let y := (device b).row (entry p (2*x))
    let z := altered b p x
    y 3=(!b) ∧ z 3=b ∧ (∀ i, i≠3 → z i=y i) ∧
      (∀ t, ∀ j≥ -18, frame z t j=frame ((device (!b)).row (entry p (2*x))) t j) := by
  have f : (device b).row (entry p (2*x)) 3=(word b).testBit 21 := suffix h b 21
  have u := Turn.isolated ((device b).row (entry p (2*x))) 3
  have g : (word b).testBit 21=(!b) := by cases b <;> decide
  rw [g] at f
  exact ⟨f,u.1.trans (by rw [f,Bool.not_not]),u.2,Ruler.same (oneBit h b)⟩

theorem switched {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) (b : Bool) :
    let y := (device b).row (entry p (2*x))
    let z := altered b p x
    detector y=device b ∧ detector z=device (!b) ∧
      Rule30.run y 14336 14318=(!b) ∧ Rule30.run z 14336 14318=b ∧
      (∀ t≤135168, event y t=(b && decide (t=67584))) ∧
      (∀ t≤135168, event z t=(!b && decide (t=67584))) := by
  have a : agrees ((device b).row (entry p (2*x))) b (entry p (2*x)) := fun _ _ => rfl
  have g : agrees (altered b p x) (!b) (entry p (2*x)) := oneBit h b
  have u := initial h a
  have v := initial h g
  exact ⟨detected b _,recognized g,u.1,v.1.trans (Bool.not_not b),u.2,v.2⟩

end Rule30.Rotor.Front.Pair.Compass.Duet
