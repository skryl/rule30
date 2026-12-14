import Rule30.CompassDuetOutput

/-!
Flip one earlier completed output. The control site and header
remain unchanged. The first scan retains its address. Both
headers now make the opposite decision from their ordinary run.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Ruler (frame)
open HeadContact (Stops)

def change (b : Bool) (k : Nat) :=
  Turn.flip (frame ((device b).row (8*k+1)) 118784) (-18)
def after (b : Bool) (k : Nat) := frame (change b k) 14336

theorem edited (b : Bool) {k : Nat} (g : k.testBit 0=false) :
    let y := frame ((device b).row (8*k+1)) 118784
    change b k (-18)=false ∧ (∀ j, j≠ -18 → change b k j=y j) ∧
      Rightmost (after b k) ((device b).row (8*k+2)) (-18) := by
  obtain ⟨_,_,a,e,_⟩ := output b g
  have u := Turn.isolated (frame ((device b).row (8*k+1)) 118784) (-18)
  refine ⟨u.1.trans (by rw [a];rfl),u.2,?_⟩
  have v := Turn.contrast (frame ((device b).row (8*k+1)) 118784) (-18) 14336
  rw [←Ruler.add,show 118784+14336=133120 by decide,e] at v
  exact v

theorem unchanged {y : Row} {b : Bool} {n : Nat}
    (h : Rightmost y ((device b).row n) (-18)) : detector y=device b := by
  have g : ∀ j≥0, y j=(device b).row n j := fun j e => h.2 j (by omega)
  have u : Tally.stored 7 1 y=Tally.stored 7 1 ((device b).row n) := by
    unfold Tally.stored
    apply congrArg List.ofFn
    funext i
    exact Ruler.same g _ _ (by omega)
  rw [←detected b n]
  unfold detector Chime.clocked
  rw [u]

theorem feedback (b : Bool) {k : Nat} (g : k.testBit 0=false) :
    let q := device b
    let z := after b k
    detector z=q ∧ Stops z q.source (q.distance 0) ∧
      Rule30.run z 14336 14318=(!b) ∧
      ∀ t≤135168, event z t=(b && decide (t=67584)) := by
  have h := (edited b g).2.2
  have a := (device b).sameStop (even (n:=8*k+2) (by omega)) h
    (by rw [←line b];exact (device b).decreasing (by decide))
  have v : (device b).raw (after b k)=(!b) := by
    have z := Bool.eq_not_of_ne (Ruler.front h 14336).1
    have t := (relay b k).2.2.2.1
    rw [Panel.raw,line,spacing]
    change frame _ 14336 (-18)=_
    rw [z]
    exact congrArg Bool.not t
  refine ⟨unchanged h,a,(raw b _).symm.trans v,?_⟩
  intro t u
  rw [event,unchanged h,Panel.event,(device b).observed a,Panel.probe,if_pos rfl,v,
    (short b).1,(short b).2,if_neg (by omega : ¬2*67584<t)]
  cases b <;> by_cases r : t=67584 <;> simp [r]

end Rule30.Rotor.Front.Pair.Compass.Duet
