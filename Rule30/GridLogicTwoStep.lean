import Rule30.GridLogicThree

/-!
A two-tick update carries its old cell exactly when one of
the two cells on its right is high. In that case the update
performs an XOR with a pair of western cells. This is a local
statement about actual rows, independent of any packet encoding.
-/
namespace Rule30.Grid.Logic
open DelayWord (replace)

def awake (y : Row) := y 2 || y 3
def source (y : Row) := y (-1) ^^ !y 0

def twoLink (x : Row) : Prop := run (replace x 1 (!x 1)) 2 1= !run x 2 1

theorem two_local (x : Row) :
    run x 2 1=if awake x then x 1 ^^ source x else x (-1) := by
  change ((x (-1) ^^ (x 0 || x 1)) ^^
    ((x 0 ^^ (x 1 || x 2)) || (x 1 ^^ (x 2 || x 3))))=_
  exact (show ∀ a b c d e : Bool,
    ((a ^^ (b || c)) ^^ ((b ^^ (c || d)) || (c ^^ (d || e))))=
    if d || e then c ^^ (a ^^ !b) else a by decide) _ _ _ _ _

theorem exact_test (x : Row) : twoLink x ↔ awake x=true := by
  rw [twoLink,two_local,two_local]
  simp only [source,awake,replace,if_neg (show (-1:Int)≠1 by decide),
    if_neg (show (0:Int)≠1 by decide),if_neg (show (2:Int)≠1 by decide),
    if_neg (show (3:Int)≠1 by decide),if_pos rfl]
  exact (show ∀ a b c d : Bool,
    ((if d then (!c ^^ (a ^^ !b)) else a)= !(if d then (c ^^ (a ^^ !b)) else a)) ↔
      d=true by decide) _ _ _ _

theorem carry_two (x : Row) (h : awake x=true) :
    run x 2 1=(x 1 ^^ source x) ∧ twoLink x := by
  exact ⟨by rw [two_local,h,if_pos rfl],(exact_test _).mpr h⟩

theorem two_controls {x y : Row} (d : Rightmost x y (-1)) :
    x 1=y 1 ∧ awake x=awake y ∧ source x≠source y ∧ run x 2 1≠run y 2 1 := by
  have k : awake x=awake y := by
    rw [awake,awake,d.2 _ (by decide),d.2 _ (by decide)]
  refine ⟨d.2 _ (by decide),k,?_,(d.after 2).1⟩
  rw [source,source,d.2 0 (by decide)]
  exact (show ∀ a b c : Bool,a≠b → (a ^^ !c)≠(b ^^ !c) by decide) _ _ _ d.1

/-- The first fresh digit toggles site 3 four ticks later. -/
theorem third_guard {x y : Row} (d : Rightmost x y (-1)) :
    run x 4 3≠run y 4 3 := (d.after 4).1

/-- A second independent digit can then toggle site 2 without
disturbing site 3. One of these four initial rows must lack the
third two-tick link. -/
theorem third_stop {x y z v : Row} (a : Rightmost x y (-1))
    (b : Rightmost x z (-2)) (c : Rightmost y v (-2)) :
    ¬(twoLink (run x 4) ∧ twoLink (run y 4) ∧
      twoLink (run z 4) ∧ twoLink (run v 4)) := by
  have need {p q : Row} (d : Rightmost p q (-2))
      (l : twoLink (run p 4)) (r : twoLink (run q 4)) : run p 4 3=true := by
    have f : Rightmost (run p 4) (run q 4) 2 := d.after 4
    rw [exact_test,awake,f.2 3 (by decide)] at l
    rw [exact_test,awake] at r
    rw [f.2 3 (by decide)]
    exact (show ∀ a b c : Bool, a≠b → (a || c)=true → (b || c)=true →
      c=true by decide) _ _ _ f.1 l r
  rintro ⟨p,q,r,s⟩
  exact third_guard a ((need b p r).trans (need c q s).symm)

end Rule30.Grid.Logic
