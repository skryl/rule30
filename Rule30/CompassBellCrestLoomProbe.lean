import Rule30.CompassBellCrestLoomOrient

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

theorem twiceRead (u : Word) (i : Nat) :
    (twice u)[2*i+1]?=u[i]? := by
  induction u generalizing i with
  | nil => simp [twice]
  | cons b u ih =>
    cases i
    · rfl
    case succ i =>
      change (b::b::twice u)[2*(i+1)+1]?=_
      rw [show 2*(i+1)+1=2*i+1+1+1 by omega,List.getElem?_cons_succ,
        List.getElem?_cons_succ,List.getElem?_cons_succ,ih]

theorem padRead {u : Word} {d : Bool} {n i : Nat}
    (p : u.length=n+d.toNat) (l : i≤n) (v : Word) :
    (pad false d u)[2*i+1]?=(u++false::v)[i]? := by
  cases d
  · rw [show pad false false u=twice u++dead from rfl]
    rw [Bool.toNat_false,Nat.add_zero] at p
    by_cases a : i<n
    · rw [List.getElem?_append_left (by rw [twiceSize];omega),twiceRead,
        List.getElem?_append_left (by omega)]
    rw [List.getElem?_append_right (by rw [twiceSize];omega),
      List.getElem?_append_right (by omega),twiceSize,p,
      show 2*i+1-2*n=1 by omega,show i-n=0 by omega];rfl
  rw [show pad false true u=twice u from rfl,twiceRead,
    List.getElem?_append_left (by rw [Bool.toNat_true] at p;omega)]

theorem laneRead {h j : Nat} (l : j<h) (g : Bool) (m : Nat) (v : Word) :
    (lane h g m++false::v)[offset h j]?=some (g ^^ m.testBit j) := by
  induction h generalizing m j with
  | zero => omega
  | succ h ih =>
    cases j
    · rw [offset,laneLow,bit,Nat.testBit_zero]
    case succ j =>
      have a : j<h := by omega
      have x := padSize false _ (laneSize h g (m/2))
      have y : 2*offset h j+1<(pad false (bit h g (m/2)) (lane h g (m/2))).length :=
        by have := offsetBound a;omega
      rw [offset,laneStep,add,Nat.testBit_succ]
      split
      · rw [if_pos rfl,List.append_assoc,List.getElem?_append_left y,
          padRead (laneSize _ _ _) (offsetBound a) v,ih a]
      rw [List.getElem?_append_left y,padRead (laneSize _ _ _) (offsetBound a) v,ih a]

theorem leftRead {h j : Nat} (l : j<h) (p : Nat×Nat) :
    (sides h false p)[offset h j]?=some (p.1.testBit j) := by
  change (lane h false p.1++other h false p.2)[offset h j]?=_
  obtain ⟨u,g⟩ := otherFirst h false p.2
  rw [g,laneRead l,Bool.false_xor]

theorem rightRead {h j : Nat} (l : j<h) (p : Nat×Nat) :
    (orient true (sides h true p))[offset h j]?=some (!p.2.testBit j) := by
  have z : orient true (sides h true p)=lane h true p.2++other h true p.1 := by
    simp [sides,lane,other,orient]
  obtain ⟨u,g⟩ := otherFirst h true p.1
  rw [z,g,laneRead l,Bool.true_xor]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
