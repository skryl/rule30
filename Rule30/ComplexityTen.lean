import Rule30.BobbinLogicTailPrimeWeightSparse

/-! A physical branching program with ten states and merging. The
one-zero marker is allowed to change the count, and the common
two-credit debit puts it back onto the selected sparse code. -/
namespace Rule30.Complexity.Sweep.Drift
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Weight.Range.Sparse
variable {α : Type}
set_option Elab.async false
set_option maxHeartbeats 2400000

def tenCode : Chain 10 where
  p := pos
  shift := 2
  first := 2
  bound := 27
  zero := rfl
  test i h := by
    have a : ∀j : Fin 19,pos j.val=0 ↔ j.val=0 := by decide +kernel
    exact a ⟨i,h⟩
  positive := by decide
  start := by decide
  upper i h := by
    have a : ∀j : Fin 19,pos j.val+2≤27 := by decide +kernel
    exact a ⟨i,h⟩

theorem tenWorks (α : Type) : sensor.Works (tenCode.scan α) := by
  apply sensor.sparse
  intro i hi
  cases i with
  | zero => exact used 0 hi
  | succ i =>
    intro x s j q h a
    have e := used (i+1) hi q h a
    rw [if_neg (by omega),Nat.add_sub_cancel] at e
    exact e

theorem ten (w : List (Layer α 10)) (v : α → Bool) :
    Rule30.run (sensor.window (tenCode.scan α) v (order w)) (2005560*w.length+13)
      (-922380*(w.length:Int)-13) = decide ((evaluate v w 0).val=0) := by
  have t : sensor.time (tenCode.scan α) (order w)=2005560*w.length+13 := by
    rw [(sensor.cost _ w).1,time]
    change (576+3636*55)*(w.length*10)+13=_
    omega
  have y : sensor.ray (tenCode.scan α) (order w)=2927940*w.length+26 := by
    rw [(sensor.cost _ w).2,width]
    change 16+(854+5308*55)*(w.length*10)+10=_
    omega
  have e := sensor.program _ v (tenWorks α) w (by decide)
  rw [Sensor.site,t,y,show (↑(2005560*w.length+13:Nat)-↑(2927940*w.length+26:Nat):Int)=
    -922380*(w.length:Int)-13 by omega] at e
  exact e

end Rule30.Complexity.Sweep.Drift
