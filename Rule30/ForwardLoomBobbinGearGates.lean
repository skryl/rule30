import Rule30.ForwardLoomBobbinGearRun

/-! All sixteen binary Boolean truth tables occur at fixed positions
in the generated tape. A word of four truth values is indexed by
00, 01, 10, 11 from most to least significant bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear
open HiddenTile.Ivy.Fifo (Word)

abbrev Gate := Fin 16

def site (g : Gate) :=
  [5147,5162,5164,5144,5158,5209,5187,5146,
   5148,5182,5204,5156,5141,5248,5268,5153][g.val]!

def test (g : Gate) (a b : Bool) := g.val.testBit (3-(2*a.toNat+b.toNat))

def strip (a b : Bool) : Word :=
  (if a then (plate 0).drop 2590 else [true,false,false,false]) ++
  slot 1 false b ++ plate (if a then 3 else 1)

theorem truth (a b : Bool) (g : Gate) :
    (strip a b)[site g-5141]?=some (test g a b) := by
  decide +revert +kernel

theorem headLength (a : Bool) :
    (lead 1 a).length=if a then 5161 else 5145 := by
  cases a
  · exact bandSize 1
  change (half 1).length=5161
  rw [half,List.length_append,sizes,sizes]
  rfl

theorem dropLead (a : Bool) :
    (lead 1 a).drop 5141=
      (if a then (plate 0).drop 2590 else [true,false,false,false]) := by
  cases a
  · change (band 1).drop 5141=[true,false,false,false]
    have h : band 1=copies X (1028+1) := rfl
    have l : (copies X 1028).length=5140 := by rw [copies.length]; rfl
    rw [h,copies.back,show 5141=5140+1 by rfl,←l,List.drop_append]
    rfl
  simp only [lead,↓reduceIte,half,show (1:Index)+3=0 by rfl]
  have l : (plate 1).length=2551 := sizes 1
  rw [show 5141=2551+2590 by rfl,←l,List.drop_append]

theorem portrait (c : Cell) :
    ∃z,(frame 1 false c).drop 5141=strip c.a c.b++z := by
  have e : 5141 ≤ (lead 1 c.a).length := by rw [headLength]; split <;> decide
  have h : slot (port 1 c.a) false c.b=slot 1 false c.b := by
    cases c.a <;> rfl
  have f : ∃r,tail 1 c.a=plate (if c.a then 3 else 1)++r := by
    cases c.a
    · exact ⟨_, List.append_assoc _ _ _⟩
    exact ⟨_, List.append_assoc _ _ _⟩
  obtain ⟨r,f⟩ := f
  refine ⟨r++slot 1 false c.spare,?_⟩
  simp only [frame,strip,List.append_assoc,h,f]
  rw [List.drop_append_of_le_length e,dropLead]

theorem gate (c : Cell) (g : Gate) :
    (frame 1 false c)[site g]?=some (test g c.a c.b) := by
  have low : 5141≤site g := by decide +revert
  have top : site g≤5268 := by decide +revert
  have l : site g-5141<(strip c.a c.b).length := by
    unfold strip
    rw [List.length_append,sizes]
    have e : 2512 ≤ width (if c.a then 3 else 1) := by split <;> decide
    omega
  obtain ⟨r,h⟩ := portrait c
  rw [←Nat.add_sub_of_le low,←List.getElem?_drop,h,List.getElem?_append_left l]
  exact truth _ _ _

theorem logic (a b : Bool) : test 1 a b=(a && b) ∧ test 7 a b=(a || b) ∧
    test 6 a b=(a ^^ b) ∧ test 14 a b=(!(a && b)) := by decide +revert

end Rule30.ForwardLoom.Bobbin.Fifo.Gear
