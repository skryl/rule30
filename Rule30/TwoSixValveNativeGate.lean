import Rule30.TwoSixValveNativeSource

/-!
Physical predicates on a loaded suffix. The DECY decision appears
unmasked at tick three. Forcing just that cell to b makes the
tick-nine result exactly X-empty AND NOT b.
-/
namespace Rule30.Two.Six.Valve.Native
open Packet (evolve)
open Ruler (frame)

private def patch (d : Digit) (b : Bool) :=
  let w := evolve (word d) 3
  if w.testBit 2=b then w else w ^^^ 4

private theorem table (d : Digit) :
    (word d).testBit 8=decide (d.val%2=1) ∧
    (evolve (word d) 2).testBit 2=decide (d.val%3≠0) ∧
    (evolve (word d) 3).testBit 2=(!decide (d.val%3≠0)) ∧
    (evolve (word d) 4).testBit 0=(decide (d.val%2=1) && decide (d.val%3≠0)) ∧
    ∀ b, (evolve (patch d b) 6).testBit 1=(decide (d.val%2=1) && !b) := by
  decide +revert +kernel

theorem contact {z : Row} {d : Digit} (h : Shows z (word d)) (b : Bool) :
    frame (force (frame z 3) (-8) b) 6 (-9)=(decide (d.val%2=1) && !b) := by
  have e : Shows (force (frame z 3) (-8) b) (patch d b) := by
    intro i
    by_cases u : i=2
    · subst i
      rw [force,if_pos (by decide)]
      dsimp only [patch]
      split
      · assumption
      rename_i y
      rw [Nat.testBit_xor,show (4:Nat).testBit 2=true by decide]
      exact (show ∀ x y : Bool, x≠y → (x ^^ true)=y by decide) _ _ y
    rw [force,if_neg (by omega),←h.after]
    dsimp only [patch]
    split
    · rfl
    have c : (4:Nat).testBit i=false := by
      by_cases l : i<2
      · have y : ∀ j : Fin 2, (4:Nat).testBit j.val=false := by decide
        exact y ⟨i,l⟩
      exact Nat.testBit_lt_two_pow (Nat.pow_lt_pow_of_lt (show 1<2 by decide) (show 2<i by omega))
    rw [Nat.testBit_xor,c,Bool.xor_false]
  exact ((e.after 6) 1).symm.trans ((table d).2.2.2.2 b)

structure Signal (z : Row) (x y : Nat) : Prop where
  first : z (-2)=decide (x=0)
  empty : frame z 2 (-8)=decide (y=0)
  active : frame z 3 (-8)=decide (0<y)
  early : frame z 4 (-10)=(decide (x=0) && decide (y=0))
  gate : ∀ b, frame (force (frame z 3) (-8) b) 6 (-9)=(decide (x=0) && !b)

theorem signal {z : Row} {x y : Nat} (h : Shows z (word (leading x y))) : Signal z x y := by
  obtain ⟨u,v⟩ := tests x y
  obtain ⟨a,b,c,d,_⟩ := table (leading x y)
  rw [u] at a d
  rw [v] at b c d
  refine ⟨(h 8).symm.trans a,((h.after 2) 2).symm.trans b,?_,
    ((h.after 4) 0).symm.trans d,?_⟩
  · exact (((h.after 3) 2).symm.trans c).trans (by cases y <;> simp)
  intro k
  rw [contact h,u]

theorem Signal.joint {z : Row} {x y : Nat} (h : Signal z x y) :
    frame z 9 (-9)=(decide (x=0) && decide (y=0)) := by
  have e := h.gate (frame z 3 (-8))
  have f : force (frame z 3) (-8) (frame z 3 (-8))=frame z 3 := by
    funext j
    unfold force
    split
    · congr 1;omega
    rfl
  rw [f,←Ruler.add,h.active] at e
  exact e.trans (by cases y <;> simp)

end Rule30.Two.Six.Valve.Native
