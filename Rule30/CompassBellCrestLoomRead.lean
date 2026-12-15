import Rule30.CompassBellCrestLoomProbe

/-!
Literal binary source locations. The projected pair for place
j uses two bits of the original tape at fixed positions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def read (h j : Nat) (w : Word) :=
  (w[4*offset h j]?.getD false, !w.reverse[4*offset h j+1]?.getD false)

theorem frontRead (u v : Word) (i : Nat) (l : i<u.length) :
    (emit u++v)[4*i]?=u[i]? := by
  induction u generalizing i with
  | nil => simp at l
  | cons b u ih =>
    change (symbol b++emit u++v)[4*i]?=_
    rw [List.append_assoc]
    cases i
    · cases b <;> rfl
    case succ i =>
      rw [List.getElem?_append_right (by rw [size];omega),size,
        show 4*(i+1)-4=4*i by omega,List.getElem?_cons_succ,ih]
      rw [List.length_cons] at l;omega

theorem rearRead (u v : Word) (i : Nat) (l : i<u.length) :
    ((u.flatMap (List.reverse ∘ symbol))++v)[4*i+1]?=(u.map (!·))[i]? := by
  induction u generalizing i with
  | nil => simp at l
  | cons b u ih =>
    rw [List.flatMap_cons,Function.comp_apply,List.append_assoc,List.map_cons]
    cases i
    · cases b <;> rfl
    case succ i =>
      rw [List.getElem?_append_right (by rw [List.length_reverse,size];omega),
        List.length_reverse,size,show 4*(i+1)+1-4=4*i+1 by omega,
        List.getElem?_cons_succ,ih]
      rw [List.length_cons] at l;omega

theorem depthPos (h : Nat) : 0<depth h := by cases h <;> rw [depth] <;> omega

theorem inside {h j : Nat} (l : j<h) (g : Bool) (p : Nat×Nat) :
    offset h j<(sides h g p).length := by
  have := depthPos h
  have := offsetBound l
  rw [prime];omega

theorem readPair {h j : Nat} (l : j<h) (p : Nat×Nat) :
    read h j (pair h p)=(p.1.testBit j,p.2.testBit j) := by
  have r : ((sides h true p).reverse.map (!·))[offset h j]?=some (!p.2.testBit j) :=
    rightRead l p
  rw [read,pair,List.append_assoc,frontRead _ _ _ (inside l _ _),leftRead l,
    List.reverse_append,List.reverse_append,List.append_assoc,emit,List.reverse_flatMap,
    rearRead _ _ _ (by rw [List.length_reverse];exact inside l _ _),r]
  simp

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
