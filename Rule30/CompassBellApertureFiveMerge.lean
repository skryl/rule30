import Rule30.CompassBellApertureFiveScript

/-!
A noninvertible five-state operation changes just one state.
When the register holds state 2 it writes 0. Otherwise it keeps
the current register value.
-/
namespace Rule30.Watched.Control.Motion.Quint

def reduce (i : State) : State := if i=2 then 0 else i
def merge := stage 0 0 0 0 4 ++ stage 48 258257355374511 0 0 21

private def verifies (i : State) (limit : Nat) :=
  check limit 112 (· == word (reduce i)) merge ⟨112,[word i]⟩

private theorem verify {x limit : Nat} {i : State} (a : verifies i limit=true) (h : Holds x i) :
    legal merge x=true ∧ Holds (result merge x) (reduce i) := by
  obtain ⟨b,c⟩ := sound (x:=x) (p:=⟨112,[word i]⟩) (List.mem_singleton.mpr h) a
  exact ⟨b,beq_iff_eq.mp c⟩

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

private theorem code0 : verifies 0 3=true := by decide +kernel
private theorem code1 : verifies 1 3=true := by decide +kernel
private theorem code2 : verifies 2 3=true := by decide +kernel
private theorem code3 : verifies 3 4=true := by decide +kernel
private theorem code4 : verifies 4 3=true := by decide +kernel

theorem merged {x : Nat} {i : State} (h : Holds x i) :
    legal merge x=true ∧ Holds (result merge x) (reduce i) := by
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=
    (show ∀ j : State,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i
  rcases v with rfl|rfl|rfl|rfl|rfl
  · exact verify code0 h
  · exact verify code1 h
  · exact verify code2 h
  · exact verify code3 h
  · exact verify code4 h

theorem merge_size : width merge=300 ∧ time merge=798 := by decide +kernel

end Rule30.Watched.Control.Motion.Quint
