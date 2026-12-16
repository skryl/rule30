import Rule30.CouplerInterruptArmed
import Rule30.CanalClimbRelayAlarm

/-! Connect both command bits and arbitrary regenerated gate outputs
on one row. The program still executes when the alarm is cancelled. -/
namespace Rule30.Coupler
namespace Gated
set_option maxRecDepth 4000
open Interrupt (command east armDecision)
open CanalClimb.Relay ForwardLoom.Braid.Relay QueueVeto.Contact

variable (p : Program) (m : Nat) (c d b : Bool) (e : Row) (a r : Bool)

def gated := command (board p m c d b e) 0 a r

theorem literal : gated p m c d b e a r 105=a ∧ gated p m c d b e a r 106=r ∧
    gated p m c d b e a r (start m)=b ∧ gated p m c d b e a r (start m+13)=d := by
  have k : 106<start m := by unfold start port Climb.edge rounds cycles;omega
  refine ⟨by simp [gated,command],by simp [gated,command],?_,?_⟩
  · rw [gated,command,if_neg (by omega),if_neg (by omega),(pins p m c d b e).1]
  rw [gated,command,if_neg (by omega),if_neg (by omega),(pins p m c d b e).2]

theorem common (d' b' a' r' : Bool) (i : Int) (u : i≠105) (z : i≠106)
    (w : i≠start m) (v : i≠start m+13) :
    gated p m c d b e a r i=gated p m c d' b' e a' r' i := by
  simp only [gated,command,Int.zero_add,if_neg u,if_neg z]
  by_cases l : i<start m+15
  · exact uniform p m c d b e d' b' e _ l w v
  obtain ⟨j,rfl⟩ : ∃ j : Int, i=start m+j := ⟨i-start m,by omega⟩
  rw [continuation _ _ _ _ _ _ _ (by omega),continuation _ _ _ _ _ _ _ (by omega)]

theorem gateOutputs (j : Nat) (h : j≤rounds m) :
    run (gated p m c d b e a r) (29*j+17) (start m+(site j+2))=p.memory d b (j+1) := by
  rw [gated,east _ _ _ _ _ _ (by unfold start port Climb.edge site rounds cycles at *;omega)]
  exact (CanalClimb.Relay.trace p m c d b e j h).2.2.2.1

theorem gatedAlarm :
    let y := gated p m c d b e a r
    let event := a=r ∨ (a=false ∧ r=true ∧ p.memory d b (rounds m+1)=c)
    ((∃ t, three y 0 t) ↔ event) ∧ ((∃ t, two y 0 t) ↔ event) := by
  have q := armDecision (ready p m c d b e) (by unfold cycles;omega) a r
  rw [output] at q
  exact q

end Gated
end Rule30.Coupler
