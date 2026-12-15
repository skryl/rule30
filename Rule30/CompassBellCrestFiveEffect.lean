import Rule30.CompassBellCrestFiveInfinite
import Rule30.CompassBellCrestFiveCode

/-!
A single generated cell can distinguish the phases indefinitely.
This comparison uses a second orbit after the indicated change.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Five.Stock

def flip (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem Supply.switch {x : Row} {j : Int} {b : Bool} (p : Supply x j b .a) :
    Supply (flip x (j+4)) j b .b := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [flip,p.1 i hi]
    simp only [show (j+↑i=j+4)=(i=4) by apply propext;omega]
    have g : ∀i : Fin 5,(if i.val=4 then !(word .a).testBit i.val
        else (word .a).testBit i.val)=(word .b).testBit i.val := by decide
    exact g ⟨i,hi⟩
  · intro i hi
    rw [flip,if_neg (by omega),p.2.1 i hi]
  intro i hi
  rw [flip,flip,if_neg (by omega),if_neg (by omega),p.2.2 _ hi]

theorem injective (b : Bool) {q r : Q} (e : move b q=move b r) : q=r := by
  cases b <;> cases q <;> cases r <;> first | rfl | contradiction

theorem separated (b : Bool) (k : Nat) :
    word (orbit b .a k)≠word (orbit b .b k) := by
  have h : orbit b .a k≠orbit b .b k := by
    induction k with
    | zero => intro e;contradiction
    | succ k ih => exact fun e => ih (injective b e)
  have u : ∀q r : Q,word q=word r → q=r := by
    intro q r;cases q <;> cases r <;> decide
  exact fun e => h (u _ _ e)

theorem effect (b : Bool) (n k : Nat) :
    let x := run (seed b .a) (65*n)
    let j : Int := -30*↑n
    x (j+4)=false ∧
      Strip (run x (13*k)) (j-6*↑k) 5 (word (orbit b .a k)) ∧
      Strip (run (flip x (j+4)) (13*k)) (j-6*↑k) 5 (word (orbit b .b k)) ∧
      word (orbit b .a k)≠word (orbit b .b k) := by
  have h := (start b .a).forever (5*n)
  rw [cycle,show 13*(5*n)=65*n by omega,show 0-6*↑(5*n)= -30*↑n by omega] at h
  exact ⟨(h.1 4 (by decide)).trans (by decide),(h.forever k).1,
    (h.switch.forever k).1,separated b k⟩

end Rule30.HiddenTile.Difference.Pivot.Five.Stock
