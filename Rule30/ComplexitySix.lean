import Rule30.ComplexityBranching
import Rule30.BobbinLogicTailPrimeWeightTwelve

/-!
One unedited execution of a six-state branching program with arbitrary
merging. The inverse installation can couple different input bits.
-/
namespace Rule30.Complexity.Sweep
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Weight.Range.Twelve
variable {α : Type}
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem six (w : List (Layer α 6)) (v : α → Bool) :
    Rule30.run (trigger.window v (order w)) (307260*w.length+13)
      (-141312*(w.length:Int)-13) = decide ((evaluate v w 0).val=0) := by
  have a : trigger.time (order w)=307260*w.length+13 := by
    rw [(trigger.cost w).1,time]
    omega
  have b : trigger.ray (order w)=448572*w.length+26 := by
    rw [(trigger.cost w).2,width]
    omega
  have r := trigger.program v w (by decide)
  rw [Trigger.site,a,b,show (↑(307260*w.length+13:Nat)-↑(448572*w.length+26:Nat):Int)=
    -141312*(w.length:Int)-13 by omega] at r
  exact r

end Rule30.Complexity.Sweep
