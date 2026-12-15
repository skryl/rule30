import Rule30.TwoFiveRearmBand

/-! Propagate the two marker phases over a geometric countdown of
arbitrary length. One reaches the signed gate exactly on its read
tick. The other still shields the same gate at that tick. -/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction (prepared strike)
open Ruler (frame)
open Rotor.Front (shift)

def restore (x : Row) (t : Nat) : Row := fun i =>
  if i<201 then stock (15+t) i else frame x t i

variable {x : Row} {n : Nat} {q : Bool}

theorem lane (h : Feed x n) (hq : x (pin n)=q) :
    Lane .right (restore x (elapsed q)) (15+elapsed q) (stop n+offset q-3) := by
  have bound : 0≤offset q := by cases q <;> decide
  have len : 5521≤stop n := by unfold stop;omega
  refine ⟨?_,⟨?_,⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩,?_⟩
  · unfold Aligned stop
    change _=90
    cases q <;> simp only [elapsed,offset,if_false,if_true,Bool.false_eq_true] <;> omega
  · intro i hi
    change i<5 at hi
    rw [restore,if_neg (by omega),marker h hq _ (by omega) (by omega),clear,stock,
      bit.same (j:=90+i) (by
        unfold stop
        cases q <;> simp only [elapsed,offset,if_false,if_true,Bool.false_eq_true] <;> omega)]
    simp only [show stop n+offset q-3+i=stop n+offset q ↔ i=3 by omega]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro j hj
  rw [Bool.false_and,Bool.xor_false,restore]
  split
  · rfl
  rw [marker h hq _ (by omega) (by omega),clear,if_neg (by omega)]

theorem early (h : Feed x n) (hq : x (pin n)=false)
    (cmd : frame x 43 200=prepared false true false 200) :
    Incoming (frame x 43) 201 (Direction.count n) := by
  let y := restore x 43
  have l := lane h hq
  change Lane .right y 58 (stop n+0-3) at l
  refine ⟨shift y 201,⟨?_,?_⟩,?_,⟨?_,⟨0,by decide,
    fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩,?_⟩
  · change frame x 43 200≠stock 58 200
    rw [cmd]
    rw [show stock 58 200=stock 820 (-1) by decide]
    exact (prepared.edge false true false).1
  · intro i hi
    exact (if_neg (by omega : ¬i+201<201)).symm
  · unfold Aligned
    change _=90
    omega
  · intro i hi
    rw [shift,show (1681:Int)+1818*Direction.count n+i+201=stop n+0-3+i by
      unfold Direction.count stop;omega]
    exact l.2.1.1 _ hi
  intro i hi
  rw [shift,l.early _ (by unfold Direction.count at hi;unfold stop;omega),
      Bool.false_and,Bool.xor_false,stock,stock]
  exact bit.same (by omega)

theorem late (h : Feed x n) (hq : x (pin n)=true) (t : Nat) (ht : t≤strike n)
    (i : Int) (lo : 201≤i) (hi : i≤203) :
    frame (frame x 43) t i=stock (58+t) i := by
  let y := restore x 22
  have l := lane h hq
  change Lane .right y 37 (stop n+29-3) at l
  have z := l.right (593+12928*n)
  have eq (j : Int) (hj : 201≤j) : frame x 22 j=y j := (if_neg (by omega)).symm
  rw [←Ruler.add,show 43+t=22+(21+t) by omega,Ruler.add,Ruler.same eq _ i lo]
  unfold strike at ht
  by_cases lt : 21+t<10*(593+12928*n)
  · rw [z.2 _ lt _ (by unfold stop;omega),show 37+(21+t)=58+t by omega]
  let u := 10*(593+12928*n)
  let v := 21+t-u
  have r : v≤1 ∧ 21+t=u+v := by unfold v u;omega
  rw [r.2,show 58+t=37+u+v by omega,Ruler.add,←phase]
  apply light_cone
  intro j _ high
  exact z.1.early j (by unfold stop;omega)

end Rule30.Two.Feedback.Five.Rearm
