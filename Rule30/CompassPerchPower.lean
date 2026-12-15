import Rule30.CompassPerchOpen

/-!
At a candidate singleton visit the opening is a pure power of
eight. Both readings of that launch recur without a genuine
visit. At every late such power the entire future of any fixed
upper half in ray coordinates has reset.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Ruler (frame)
open Queue (panel)
open CTS (Program)

variable {p : Program} {w : Word} {i t : Nat}

theorem pure (a : candidate p w i t) :
    origin p w+t+2^index p w i=2^(index p w i+3) := by
  rw [a,Queue.formula,show Queue.body [true]=6 by rfl,Nat.pow_add]
  omega

theorem aligned (a : candidate p w i t) :
    stamp p w+begin p w i t=(panel p).P*8^(offset p w+i+1) := by
  rw [stamp,begin,←Nat.mul_add,←Nat.add_assoc,←origin,pure a,index,←Nat.mul_succ,Nat.pow_mul]

theorem openingRow (a : candidate p w i t) :
    frame ((code p).row w) (begin p w i t)=(board p w).row (2^(index p w i+3)) := by
  rw [←pure a,origin,begin,encoded,ready,Queue.Splice.deck,Nat.add_assoc,Queue.Splice.add]
  rfl

theorem pair (a : candidate p w i t) :
    ¬hit ((code p).row w) (begin p w i t) (high p w i) ∧
      hit ((code p).row w) (begin p w i t) (low p w i) := by
  let s := board p w
  let j := index p w i
  have c : s.tap (j+1)+631≤base p w := covered p w i
  have d : s.tap (j+3)+631≤base p w := by
    have := s.decreasing (by omega : j+1<j+3)
    omega
  rw [hit_iff,openingRow a,hit_iff,openingRow a]
  have y := readOdd s (tail p w) (j+1) 4 c
  have z := readOdd s (tail p w) (j+3) 1 d
  rw [hit_iff,Ruler.origin,show 2^(j+1)*4=2^(j+3) by rw [Nat.pow_add 2 (j+1) 2]] at y
  rw [hit_iff,Ruler.origin,Nat.mul_one] at z
  exact ⟨fun h => (by decide : ¬4%2=1) (y.mp h),z.mpr rfl⟩

theorem upperReset {r : Int} (a : candidate p w i t) (h : horizon p w r≤i) :
    rail (frame ((code p).row w) (begin p w i t)) r=rail (raw p w) r := by
  have v : (board p w).tap (index p w i+1)<r := late h
  have z := (board p w).decreasing (by omega : index p w i+1<index p w i+3)
  rw [openingRow a,←Nat.mul_one (2^_)]
  exact powers _ _ _ (by omega) _

end Rule30.Rotor.Front.Pair.Compass.Perch
