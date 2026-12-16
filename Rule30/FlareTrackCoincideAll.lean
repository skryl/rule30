import Rule30.FlareTrackCoincideReplay

/-! One row presents every possible input triple successively to the stationary gate, with fourteen resets and one alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

def trial := 8333
def examples (i : Nat) := [2,5,0,5,1,5,6,3,4,0,4,0,0,6,7][i]?.getD 0

private theorem enabled : ready.testBit (trial%65536)=true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem trace : ∀ i : Fin 15,measured trial i.val=examples i.val := by decide +kernel

private theorem before : ∀j<14,measured trial j≠7 := by
  have e : ∀ j : Fin 14,examples j.val≠7 := by decide +kernel
  intro j b
  rw [trace ⟨j,by omega⟩]
  exact e ⟨j,b⟩

theorem readings (m : Nat) (e : i≤14) :
    value (run (board m trial) (11*i)) m=examples i := by
  rw [record enabled (fun j hj => before j (by omega))]
  exact trace ⟨i,by omega⟩

theorem covers (m : Nat) (k : Fin 8) :
    ∃i,i≤14 ∧ value (run (board m trial) (11*i)) m=k.val := by
  let atIndex (z : Fin 8) := [2,4,0,7,8,1,6,14][z.val]?.getD 0
  have a : ∀z : Fin 8,atIndex z≤14 ∧ examples (atIndex z)=z.val := by
    unfold atIndex;decide +kernel
  exact ⟨_,(a k).1,(readings m (a k).1).trans (a k).2⟩

theorem allRows (m : Nat) :
    (∀i≤14,Armed (run (board m trial) (11*i)) m) ∧
    (∀i<14,¬high (run (board m trial) (11*i)) m) ∧
    high (run (board m trial) 154) m ∧
    Column.initialPair (board m trial) (401+286*m) ∧
    Column.Heartbeat.breaks (board m trial) (402+286*m) := by
  have r : measured trial 14=7 := trace ⟨14,by omega⟩
  refine ⟨fun i e => (standing (i:=i) enabled (fun j g => before j (by omega)) m).1,
    ?_,allThree.mpr ((record enabled before m).trans r),observed enabled before r m⟩
  intro i e
  rw [allThree,record enabled (fun j g => before j (by omega))]
  exact before i e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
