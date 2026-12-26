import Rule30.SuccinctWestCubeBeat
import Rule30.SuccinctWestCubeRun

/-! A second use of the same local transition predicate, this time
for all four inputs. This is one tested transition at the decision,
without a claim of ordinary rhythm preceding that transition. -/
namespace Rule30.Succinct.West.Wave.Cube.Four.Clock
open Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 2500000
attribute [local irreducible] Rule30.run

variable {x : Row} {k : Nat} {u v e q : Bool}

theorem transition (h : Ready x k u v e q) :
    Patch.read (run x (date k-1)) 1=(true,true) ∧
    Patch.read (run x (date k)) 0=(u && v && e,false) := by
  have z : ∀u v e,(evolve (near u v e) 15).testBit 2=true ∧
      (evolve (near u v e) 15).testBit 3=true := by decide +kernel
  have a := triple h
  constructor
  · rw [show date k-1=17152*k+(49+15) by unfold date;omega,Patch.read]
    exact Prod.ext ((result a 15 2 (by decide) (by decide)).trans (z u v e).1)
      ((result a 15 3 (by decide) (by decide)).trans (z u v e).2)
  exact Prod.ext (receive a).1 ((wordAt a 1 (by decide)).trans (by simp))

theorem generated (h : Ready x k u v e q) :
    Patch.Break (run x (date k-1)) 1 ↔ (u && v && e)=true := by
  rw [Patch.Break,←run_add,show date k-1+1=date k by unfold date;omega,
    show (1:Int)-1=0 by decide,(transition h).1,(transition h).2]
  cases u <;> cases v <;> cases e <;> decide +kernel

theorem switch (h : Ready x (8*k) u v e q) :
    let event := Patch.Break (run x (date (8*k)-1)) 1
    (event ↔ run x (date (8*k)+12) 5≠q) ∧
    (¬event ↔ Dock.alarm.fires (run x (date (8*k)))) := by
  dsimp only
  rw [generated h,flip h,(receive (triple h)).2]
  cases u <;> cases v <;> cases e <;> cases q <;> decide +kernel

end Rule30.Succinct.West.Wave.Cube.Four.Clock
