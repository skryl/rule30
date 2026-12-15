import Rule30.HiddenTileDifferenceCode

/-!
The direct nonzero test uses one disjoint interval of 16,560
cells per original input bit. Changing that bit changes only
the contents of this interval.
-/
namespace Rule30.HiddenTile.Difference
open Balance (block position launch)

theorem packet (k : Nat) (u v : List Bool) (b : Bool) :
    Strip ((code k).row (u++b::v))
      (position k (u++b::v).length (u.length+1)) 8280 (block b) := by
  rw [encoded]
  intro i hi
  rw [board,if_neg (by
    unfold start gate stop position launch Balance.port Balance.time
    rw [List.length_append,List.length_cons];omega)]
  exact Balance.packet k u v b i hi

theorem replace (k : Nat) (u v : List Bool) (b : Bool) (i : Int) :
    let j := position k (u++b::v).length (u.length+1)
    (code k).row (u++b::v) i=
      if j≤i ∧ i<j+8280 then (block b).testBit (i-j).toNat
      else (code k).row (u++false::v) i := by
  dsimp only
  rw [encoded,encoded,board,board]
  have a := Balance.replace k u v b i
  dsimp only at a
  rw [a,show (u++false::v).length=(u++b::v).length by simp]
  split
  · rename_i l
    rw [if_neg (by
      unfold start gate stop position launch Balance.port Balance.time at *
      simp only [List.length_append,List.length_cons] at *;omega)]
  rfl

def slot (n r : Nat) : Int := 90+2280*↑n-16560*↑(r+1)
def doubleBlock (b : Bool) := 2^8280*block b+block b

theorem twice_cons (u v : List Bool) (b : Bool) :
    twice (u++b::v)=twice u++b::b::twice v := by
  unfold twice
  rw [List.flatMap_append,List.flatMap_cons];rfl

set_option exponentiation.threshold 9000 in
theorem doublePacket (u v : List Bool) (b : Bool) :
    Strip (nonzero.row (u++b::v)) (slot (u++b::v).length u.length) 16560 (doubleBlock b) := by
  let n := (u++b::v).length
  change Strip ((code n).row (twice (u++b::v))) _ _ _
  rw [twice_cons]
  have f := packet n (twice u) (b::twice v) b
  have g := packet n (twice u++[b]) (twice v) b
  simp only [List.append_assoc,List.cons_append,List.nil_append] at g
  have a : position n (twice u++b::b::twice v).length ((twice u).length+1)=
      slot (u++b::v).length u.length+8280 := by
    unfold position slot launch Balance.port Balance.time n
    simp only [List.length_append,List.length_cons,(doubled _).1];omega
  have z : position n (twice u++b::b::twice v).length ((twice u++[b]).length+1)=
      slot (u++b::v).length u.length := by
    unfold position slot launch Balance.port Balance.time n
    simp only [List.length_append,List.length_cons,List.length_nil,(doubled _).1];omega
  rw [a] at f
  rw [z] at g
  have e : block b<2^8280 := by
    have r := Balance.small 0 (Balance.payload [b])
    rw [(Balance.spanOf _).1] at r
    exact r
  rw [show slot (u++b::v).length u.length=
    slot (u++b::v).length u.length+8280-↑(8280:Nat) by omega] at g
  have p := Pace.join g f e
  rw [show slot (u++b::v).length u.length+8280-↑(8280:Nat)=
    slot (u++b::v).length u.length by omega] at p
  exact p

theorem doubleReplace (u v : List Bool) (b : Bool) (i : Int) :
    let j := slot (u++b::v).length u.length
    nonzero.row (u++b::v) i=
      if j≤i ∧ i<j+16560 then (doubleBlock b).testBit (i-j).toNat
      else nonzero.row (u++false::v) i := by
  dsimp only
  let j := slot (u++b::v).length u.length
  by_cases inside : j≤i ∧ i<j+16560
  · rw [if_pos inside]
    have a := doublePacket u v b (i-j).toNat (by omega)
    rwa [show slot (u++b::v).length u.length+↑(i-j).toNat=i by unfold j at *;omega] at a
  rw [if_neg inside]
  let n := (u++b::v).length
  change (code n).row (twice (u++b::v)) i=
    (code (u++false::v).length).row (twice (u++false::v)) i
  rw [show (u++false::v).length=n by simp [n],twice_cons,twice_cons]
  have a := replace n (twice u) (b::twice v) b i
  have z := replace n (twice u++[false]) (twice v) b i
  dsimp only at a z
  rw [if_neg (by
    unfold j slot n position launch Balance.port Balance.time at *
    simp only [List.length_append,List.length_cons,(doubled _).1] at *;omega)] at a
  rw [if_neg (by
    unfold j slot n position launch Balance.port Balance.time at *
    simp only [List.length_append,List.length_cons,List.length_nil,(doubled _).1] at *;omega)] at z
  simp only [List.append_assoc,List.cons_append,List.nil_append] at z
  exact a.trans z

end Rule30.HiddenTile.Difference
