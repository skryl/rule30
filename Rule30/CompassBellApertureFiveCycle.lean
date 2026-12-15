import Rule30.CompassBellApertureFiveCore

/-!
A four-cycle makes it possible to use three distinct five-state
instructions at exactly the same time and displacement.
-/
namespace Rule30.Watched.Control.Motion.Quint

def around (i : State) : State := [1,2,3,0,4][i.val]!
def loopFour := stage 0 0 0 0 6 ++ stage 48 111920715120607 0 0 21

private def works (i : State) (limit : Nat) :=
  check limit 112 (· == word (around i)) loopFour ⟨112,[word i]⟩

private theorem checked {x limit : Nat} {i : State} (a : works i limit=true) (h : Holds x i) :
    legal loopFour x=true ∧ Holds (result loopFour x) (around i) := by
  obtain ⟨b,c⟩ := sound (x:=x) (p:=⟨112,[word i]⟩) (List.mem_singleton.mpr h) a
  exact ⟨b,beq_iff_eq.mp c⟩

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

private theorem cycle0 : works 0 5=true := by decide +kernel
private theorem cycle1 : works 1 3=true := by decide +kernel
private theorem cycle2 : works 2 3=true := by decide +kernel
private theorem cycle3 : works 3 3=true := by decide +kernel
private theorem cycle4 : works 4 3=true := by decide +kernel

theorem cycled {x : Nat} {i : State} (h : Holds x i) :
    legal loopFour x=true ∧ Holds (result loopFour x) (around i) := by
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=
    (show ∀ j : State,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i
  rcases v with rfl|rfl|rfl|rfl|rfl
  · exact checked cycle0 h
  · exact checked cycle1 h
  · exact checked cycle2 h
  · exact checked cycle3 h
  · exact checked cycle4 h

end Rule30.Watched.Control.Motion.Quint
