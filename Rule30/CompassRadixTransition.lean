import Rule30.CompassRadixSlots

/-!
A digit advances by one write. If it is full, a high write
changes the sign. That same field then encodes digit zero.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (gray)

theorem localChange {m d : Nat} (b : d<m) (w h i : Nat) :
    decide (i<ones w m (d+1) h)=
      (decide (i<ones w m d h) ^^ decide (i=if sign w m h then m-d-1 else d)) := by
  unfold ones
  cases sign w m h <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem advance {w m d : Nat} (a : m≤w) (b : d<m) (h : Nat) :
    moves w (block w m d h) (block w m (d+1) h) := by
  obtain ⟨p,t⟩ := nextSlot a b h
  apply sufficient t
  intro i
  unfold block
  by_cases u : i≤m
  · rw [data _ _ _ _ u,data _ _ _ _ u,localChange b]
  rw [decide_eq_false (by omega),Bool.xor_false]
  by_cases v : i≤w
  · rw [mask _ _ _ _ (by omega) v,mask _ _ _ _ (by omega) v]
  rw [show i=w+1+(i-(w+1)) by omega,rest a,rest a]

theorem same {w m h v : Nat} (p : moves (w+1) h v)
    {i : Nat} (u : i≤w) :
    (gray (block w m 0 v)).testBit i=(gray (block w m m h)).testBit i := by
  have e : ones w m 0 v=ones w m m h := by
    rw [ones,ones,reversed (opposite p)]
    cases sign w m h <;> simp
  rw [block,block,e]
  by_cases b : i≤m
  · rw [data _ _ _ _ b,data _ _ _ _ b]
  rw [mask _ _ _ _ (by omega) u,mask _ _ _ _ (by omega) u]

theorem overflow {w m h v : Nat} (a : m≤w) (p : moves (w+1) h v) :
    moves w (block w m m h) (block w m 0 v) := by
  obtain ⟨j,u,f⟩ := p
  apply sufficient (carrySlot a u)
  intro i
  by_cases b : i≤w
  · rw [same ⟨j,u,f⟩ b,decide_eq_false (by omega),Bool.xor_false]
  rw [show i=w+1+(i-(w+1)) by omega,block,block,rest a,rest a,f,change,
    decide_eq_decide.mpr (show i-(w+1)=j ↔ w+1+(i-(w+1))=w+1+j by omega)]

end Rule30.Rotor.Front.Pair.Compass.Radix
