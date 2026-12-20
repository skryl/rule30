import Rule30.ComplexityBranching
import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
Unconditional three-state execution. The raw field packed into the
light cone can depend on multiple input bits. This theorem needs no
unverified components and asserts no independent wiring.
-/
namespace Rule30.Complexity.Sweep
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Weight.Six
variable {α : Type}
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem three (w : List (Layer α 3)) (v : α → Bool) :
    Rule30.run (trigger.window v (order w)) (88140*w.length+13)
      (-40518*(w.length:Int)-13) = decide ((evaluate v w 0).val=0) := by
  have a : trigger.time (order w)=88140*w.length+13 := by
    rw [(trigger.cost w).1]
    change (292+3636*(2*3+2))*(w.length*3)+13=_
    omega
  have b : trigger.ray (order w)=128658*w.length+26 := by
    rw [(trigger.cost w).2]
    change 16+(422+5308*(2*3+2))*(w.length*3)+10=_
    omega
  have r := trigger.program v w (by decide)
  rw [Trigger.site,a,b,show (↑(88140*w.length+13:Nat)-↑(128658*w.length+26:Nat):Int)=
    -40518*(w.length:Int)-13 by omega] at r
  exact r

end Rule30.Complexity.Sweep
