import Rule30.DoubleTapeStrideShift
import Rule30.DoubleTapeDispatchQuick

/-!
A 10-cell eastbound pulse and a marker within reach of that pulse.
The solitary pulse seeds the west lane. A marker 14 cells from
the first changed cell switches the result to the east lane.
Only the first two cells at the marker are read.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def patch (j : Int) := decide (-16≤j ∧ j< -6) && (677:Nat).testBit (j+16).toNat
def pulse : Row := fun j => stock 0 j ^^ patch j
def contact : Row := fun j => if j= -2 then false else pulse j

theorem patch.low (j : Int) (lt : j< -16) : patch j=false := by
  rw [patch,decide_eq_false (by omega),Bool.false_and]

theorem patch.high (j : Int) (hi : -6≤j) : patch j=false := by
  rw [patch,decide_eq_false (by omega),Bool.false_and]

theorem pulse.high (j : Int) (hi : -6≤j) : pulse j=stock 0 j := by
  rw [pulse,patch.high _ hi,Bool.xor_false]

theorem pulse.low (j : Int) (lt : j< -16) : pulse j=stock 0 j := by
  rw [pulse,patch.low _ lt,Bool.xor_false]

private def block (x : Row) (j : Int) (n : Nat) := pack (fun i => x (j+i)) n

private theorem fits (x : Row) (j : Int) (n : Nat) : Fits x j n (block x j n) := by
  intro i hi
  rw [block,pack_bit,decide_eq_true hi,Bool.true_and]

private def Check (x : Row) (j : Int) (n t k : Nat) (s : Form) (r : Nat) :=
  let w := block x j n
  let z := evolve w t
  k+s.span+s.group.width≤Quick.clear w n t ∧
  LowEq z (block (stock t) j k) k ∧
  LowEq (z >>> k) s.word s.span ∧
  r<s.group.count ∧ LowEq (z >>> (k+s.span)) (s.group.word r) s.group.width

private instance (x : Row) (j : Int) (n t k : Nat) (s : Form) (r : Nat) :
    Decidable (Check x j n t k s r) := by unfold Check;dsimp only;infer_instance

private theorem launch {x : Row} {j : Int} {n t k r : Nat} {s : Form}
    (early : ∀ i<j+2*t, x i=stock 0 i) (align : Aligned s t (j+k))
    (check : Check x j n t k s r) : Lane s (frame x t) t (j+k) := by
  obtain ⟨wide,low,main,valid,extra⟩ := check
  have h := Quick.reveal (fits x j n) t
  refine ⟨align,⟨?_,r,valid,?_⟩,?_⟩
  · intro i hi
    rw [show j+↑k+↑i=j+↑(k+i:Nat) by omega,h _ (by omega)]
    have e := main.read i hi
    rwa [Nat.testBit_shiftRight] at e
  · intro i hi
    rw [show j+↑k+↑s.span+↑i=j+↑(k+s.span+i:Nat) by omega,h _ (by omega)]
    have e := extra.read i hi
    rwa [Nat.testBit_shiftRight] at e
  intro i lt
  rw [Bool.false_and,Bool.xor_false]
  by_cases before : i<j
  · rw [←Nat.zero_add t,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => early _ (by omega))
  have a := (h (i-j).toNat (by omega)).trans ((low.read _ (by omega)).trans
    ((fits (stock t) j k) _ (by omega)).symm)
  rwa [show j+↑(i-j).toNat=i by omega] at a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem west : Check pulse (-738) 1055 361 302 .left 6 := by decide +kernel

private theorem east (x : Row) (h : ∀ i<0, x i=contact i) :
    Check x (-100) 100 42 37 .right 0 := by
  have eq : block x (-100) 100=block contact (-100) 100 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [block,block,pack_bit,pack_bit]
    by_cases small : i<100
    · rw [h _ (by omega)]
    rw [decide_eq_false small,Bool.false_and,Bool.false_and]
  unfold Check
  rw [eq]
  decide +kernel

theorem pulse.left : Lane .left (frame pulse 361) 361 (-436) :=
  launch pulse.low (by unfold Aligned;decide) west

theorem contact.right {x : Row} (h : ∀ i<0, x i=contact i) :
    Lane .right (frame x 42) 42 (-63) := by
  apply launch _ (by unfold Aligned;decide) (east x h)
  intro i lt
  rw [h _ (by omega),contact,if_neg (by omega),pulse.low _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
