import Rule30.TwoFiveVelocityRun

/-! A four-tick exit from every Compass count into a guarded bit.
The zero query consumes just one site below the record. -/
namespace Rule30.Two.Feedback.Five.Velocity
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Packet Plan.Packed Routing Routing.Op

def reader : Op := ⟨4,4,10,4⟩
def boundary (y : Row) : Row := fun j => reader.load y (j-3)
def sample (c : Nat) : Nat := if c=0 then 317 else 469

private theorem safe : reader.Safe := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel

variable {x y : Row} {c k : Nat}

theorem sampled (r : Record c x) : Has x 0 9 (sample c) := by
  intro i hi
  by_cases z : c=0
  · subst c
    have a := r.2.1 i (by change i<25;omega)
    have e (j : Fin 9) : (sample 0).testBit j.val=Form.left.word.testBit j.val := by
      decide +revert +kernel
    exact (e ⟨i,hi⟩).trans a.symm
  have e (j : Fin 9) : (469:Nat).testBit j.val=stock 0 (0+j.val) := by
    decide +revert +kernel
  rw [sample,if_neg z,r.1 _ (by omega) (by rw [gap,if_neg z];omega)]
  exact e ⟨i,hi⟩

theorem armRead (r : Record c x) (l : LeftEq x (boundary y)) :
    LeftEq (shift x 3) (reader.load y) := by
  intro i hi
  by_cases lo : i+3<0
  · rw [shift,l _ lo,boundary,Int.add_sub_cancel]
  let j := (i+3).toNat
  have e := (sampled r j (by unfold j;omega)).symm
  have p := (ready safe y).1 (j+1) (by change j+1<4;unfold j;omega)
  rw [show (0:Int)+j=i+3 by unfold j;omega] at e
  rw [show -(↑reader.width:Int)+↑(j+1:Nat)=i by change -(↑(4:Nat):Int)+_=i;unfold j;omega] at p
  rw [shift,e,←p]
  have q (b : Bool) (i : Fin 3) :
      (if b then 317 else 469 : Nat).testBit i.val=reader.bits.testBit (i.val+1) := by
    decide +revert +kernel
  simpa [sample] using q (decide (c=0)) ⟨j,by unfold j;omega⟩

theorem readout (r : Record c x) (l : LeftEq x (boundary y)) :
    let z := Guarded.after x 4 1
    LeftEq z y ∧ z 0=decide (c=0) ∧ z 1=true := by
  obtain ⟨p,u⟩ := readied safe (armRead r l)
  have f : Has x (-1) 1 0 := by
    intro i hi
    rw [show i=0 by omega]
    exact p 0 (by decide)
  have a := f.append (m:=9) (b:=sample c) (sampled r)
  have b := a.after (m:=2) 4 (by decide)
  have table (n : Nat) :
      (evolve (join 1 1 0 (sample n)) 4).testBit 0=decide (n=0) ∧
      (evolve (join 1 1 0 (sample n)) 4).testBit 1=true := by
    by_cases zero : n=0
    · subst n;decide
    rw [sample,if_neg zero,decide_eq_false zero];decide
  have t := table c
  refine ⟨?_,(b 0 (by decide)).symm.trans t.1,(b 1 (by decide)).symm.trans t.2⟩
  intro i hi
  have z := u i hi
  change run (shift x 3) 4 (i+4-4)=y i at z
  rw [show shift x 3=(fun j => x (j- -3)) by funext j;rw [shift,show j- -3=j+3 by omega],
    Recurrent.translate] at z
  rw [Guarded.after,shift,Ruler.frame,show i+ -↑(1:Nat)+↑(4:Nat)=i+4-4- -3 by omega,z]

theorem boundary.preserve (a : Pins x k y) : Pins (boundary x) (1+k) (boundary y) :=
  fun i lo hi => Routing.Op.preserve safe a (i-3)
    (by change -(↑(4+k:Nat):Int)≤_;omega) (by omega)

end Rule30.Two.Feedback.Five.Velocity
