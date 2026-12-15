import Rule30.DoubleTapeDirection

/-! Exact packed simulation of a suffix immediately below ray 201.
The stock above it returns every 101 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def Strip (x : Row) (width v : Nat) :=
  v<2^width ∧ Fits x (201-width) width v ∧ ∀ j≥201, x j=stock 0 j

variable {x : Row} {width v : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem bandUpperBits (i : Fin 202) :
    stock 0 (201+i.val)=stockWord.testBit i.val := by
  decide +revert +kernel

theorem Strip.slice (h : Strip x width v) (n i : Nat) (hn : n≤101) (hi : i<width) :
    frame x n ((201-width)+i)=(evolve (v ||| (stockWord <<< width)) n).testBit i := by
  let w := v ||| (stockWord <<< width)
  let y : Row := fun j => w.testBit (j-(201-width)).toNat
  have packed : Packed y (201-width) w := by
    intro i
    unfold y
    rw [show ((201-width)+(i:Int)-(201-width)).toNat=i by omega]
  have eq (j : Int) (lo : (201-width)≤j) (hi : j<403) : x j=y j := by
    let i := (j-(201-width)).toNat
    change x j=w.testBit i
    rw [show w=v ||| (stockWord <<< width) by rfl,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i<width
    · rw [decide_eq_false (by omega : ¬width≤i),Bool.false_and,Bool.or_false]
      have e := h.2.1 i small
      rwa [show ((201-width):Int)+i=j by unfold i;omega] at e
    have high : 201≤j := by unfold i at small;omega
    have bound : v<2^i := Nat.lt_of_lt_of_le h.1
      (Nat.pow_le_pow_right (by decide : 0<2) (show width≤i by omega))
    rw [h.2.2 _ high,decide_eq_true (by omega : width≤i),Bool.true_and,
      Nat.testBit_lt_two_pow bound,Bool.false_or]
    have e := bandUpperBits ⟨i-width,by unfold i;omega⟩
    dsimp only at e
    rwa [show (201:Int)+↑(i-width:Nat)=j by unfold i;omega] at e
  have a : frame x n ((201-width)+i)=frame y n ((201-width)+i) :=
    light_cone fun j low high => eq j (by omega) (by omega)
  exact a.trans (packed.after n i)

theorem Strip.chunk (h : Strip x width v) :
    Strip (frame x 101) width (evolve (v ||| (stockWord <<< width)) 101 &&& Rule30.Plan.Packed.ones width) := by
  refine ⟨Nat.lt_of_le_of_lt Nat.and_le_right ?_,?_,?_⟩
  · rw [Rule30.Plan.Packed.ones,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  · intro i hi
    rw [Strip.slice h 101 i (by omega) hi,Nat.testBit_and,
      Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true]
  intro j hj
  rw [Ruler.same h.2.2 101 j hj,phase,stock,stock]
  exact bit.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
