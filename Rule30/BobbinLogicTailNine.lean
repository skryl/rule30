import Rule30.BobbinLogicTailFront
import Rule30.BobbinLogicReturnCallsAgesDirectPrismJoint

/-! Native filtering leaves one candidate terminal through nine
emitted highs. Check the four matching middle words individually on
the autonomous sweeps. Only the rejection of these pairs is proved
here. Completeness of their enumeration rests on the native search. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Front
open Ages.Fold (root image spell)
open Ages.Fold.Prism.Orbit (test screened)
set_option Elab.async false
set_option maxRecDepth 30000

def nine : Tape := [3,4,1,4,0,3,4,2,3]
def matching : List Tape :=
  [ [1,2,1,3,3,3,2,4,1,0,0,4,0,0,0,2,1,3,2,1],
    [3,2,0,3,0,1,2,2,4,3,0,1,0,0,2,1,4,3,2,1],
    [2,1,3,3,1,4,3,3,0,1,0,1,4,0,1,0,2,2,1,0],
    [0,1,3,0,3,1,1,3,1,2,4,2,3,0,0,1,0,4,2,0] ]

theorem drift : ∀w∈matching,test 13 (Ages.Fold.Prism.Orbit.start true (spell 1 w) (spell 3 nine))=false := by
  decide +kernel

theorem rejected {m t : Tape} (u : root t=3) (v : image t=nine) (w : image m∈matching) :
    ¬∀b,Clock.Key b m t := by
  intro k
  obtain ⟨a,_,_,z⟩ := screened k
  rw [u] at a
  have r := (show ∀i : Digit,i+3=4 → i=1 by decide) _ a
  have f := z true 13
  rw [r,u,v,drift _ w] at f
  contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Front
