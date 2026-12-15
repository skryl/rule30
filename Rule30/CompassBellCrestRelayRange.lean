import Rule30.CompassBellCrestRelaySignal

/-!
At the very same length there are arbitrarily many possible
first-mark times and a live trajectory with no mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare
open Queue.Flare.Relay (Active atStep)
open Pulse (Word)

def parts (m i : Nat) : Word :=
  List.ofFn fun j : Fin m => decide (j.val+1≠i)

def sampleTape (m i : Nat) := tape (decide (i=0)) (parts m i) (decide (m+1≠i))

theorem partsLength (m i : Nat) : (parts m i).length=m := List.length_ofFn

theorem sameLength (m i : Nat) : (sampleTape m i).length=3*(m+1)+1 := by
  rw [sampleTape,lengths,partsLength]

private theorem later (m i j : Nat) :
    (parts m i++[decide (m+1≠i)])[j]?=some false ↔ j+1=i ∧ i≤m+1 := by
  by_cases e : j<m
  · rw [List.getElem?_append_left (by rw [partsLength];omega),
      List.getElem?_eq_getElem (by rw [partsLength];omega)]
    simp [parts];omega
  rw [List.getElem?_append_right (by rw [partsLength];omega),partsLength]
  by_cases f : j=m
  · subst j;simp;omega
  rw [List.getElem?_eq_none (by simp;omega)]
  simp;omega

theorem firstChoice (m i : Nat) (e : i≤m+1) :
    FirstMark (sampleTape m i) (3*(m+1+i)+1) ∧
    first (code.row (sampleTape m i)) (40+286*(m+1+i)) := by
  have h : FaultAt (decide (i=0)) (parts m i++[decide (m+1≠i)]) i := by
    constructor
    · cases i
      · rfl
      exact (later ..).mpr ⟨rfl,e⟩
    intro j l
    cases j
    · simp [Fault];omega
    rw [Fault,later];omega
  rw [encoded,sampleTape]
  simpa only [partsLength] using And.intro (generated _ _ _ h) (fired _ _ _ h)

theorem noChoice (m : Nat) :
    (∀ j, Active (atStep (sampleTape m (m+2)) j)) ∧
    ¬rings (code.row (sampleTape m (m+2))) := by
  have h : Clear (parts m (m+2)++[decide (m+1≠m+2)]) :=
    fun j u => by have := (later ..).mp u;omega
  rw [encoded,sampleTape,decide_eq_false (show m+2≠0 by omega)]
  exact ⟨endless _ _ h,silent _ _ h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
