import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighAlign

/-! A separate direct initialization of the field exposes all five
inputs as literal independent sites. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (ray)

def pins (a b c d e : Bool) : Row := fun j =>
  if j≤0 then terminal j else
  if j≤108 then field.word.testBit (j-1).toNat else
  if j=109 then a else if j=110 then b else if j=111 then c else
  if j=112 then d else if j=113 then e else false

theorem west (a b c d e : Bool) (i : Int) (l : i≤ -14) : pins a b c d e i=wall i := by
  rw [pins,if_pos (by omega),terminal,if_neg (by omega)]

theorem east (a b c d e : Bool) (i : Int) (l : 113<i) : pins a b c d e i=false := by
  simp only [pins]
  repeat' rw [if_neg (by omega)]

theorem ready (a b c d e : Bool) : valid (pins a b c d e) [] false := by
  refine ⟨?_,rfl,rfl⟩
  intro j l
  rw [pins,if_pos l]
  rfl

theorem window (a b c d e : Bool) : Exact (pins a b c d e) field := by
  intro k l
  have f : field.width=108 := rfl
  rw [pins,if_neg (by omega),if_pos (by omega),show ((↑k:Int)+1-1).toNat=k by omega]

theorem independent (a b c d : Bool) (i : Int) (l : i≠113) :
    pins a b c d false i=pins a b c d true i := by simp [pins,l]

theorem allFive (a b c d e : Bool) (m : Nat) :
    let x := Wake.view (pins a b c d e) 4
    sample (ray x (5*m)) (2*↑m)=digits (count (entry (gate a b c d e)) m) ∧
      acts x (5*m) (2*↑m) :=
  active (ready a b c d e) (window a b c d e) m

theorem readBack (e : Bool) :
    let x := pins true true true false e
    x 111=true ∧ x 113=e ∧ Rule30.run x 5 108=(!e) ∧ Rule30.run x 20 99=e ∧
    Exact (Wake.view x 4) (shape (entry e)) := by
  have r := returned (ready true true true false e) (window true true true false e)
    rfl rfl rfl rfl
  exact ⟨rfl,rfl,r.1,r.2.1,r.2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
