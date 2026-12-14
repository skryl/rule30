import Rule30.WatchDuet

/-!
Twelve kernel checks, one per elementary command and input pair.
The indicated bound limits the number of tracked low words. No
bound on the initial right word is needed.
-/
namespace Rule30.Watched.Control.Motion.Duet

set_option maxHeartbeats 180000000
set_option maxRecDepth 24000

private theorem turn0 : certificate .turn 0 6=true := by decide +kernel
private theorem turn1 : certificate .turn 1 6=true := by decide +kernel
private theorem turn2 : certificate .turn 2 6=true := by decide +kernel
private theorem turn3 : certificate .turn 3 6=true := by decide +kernel

private theorem cycle0 : certificate .cycle 0 9=true := by decide +kernel
private theorem cycle1 : certificate .cycle 1 6=true := by decide +kernel
private theorem cycle2 : certificate .cycle 2 11=true := by decide +kernel
private theorem cycle3 : certificate .cycle 3 13=true := by decide +kernel

private theorem merge0 : certificate .merge 0 9=true := by decide +kernel
private theorem merge1 : certificate .merge 1 6=true := by decide +kernel
private theorem merge2 : certificate .merge 2 5=true := by decide +kernel
private theorem merge3 : certificate .merge 3 14=true := by decide +kernel

theorem correct {x : Nat} {i : State} (h : Holds x i) (o : OpCode) :
    legal (packet o) x=true ∧ Holds (result (packet o) x) (act o i) := by
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 :=
    (show ∀ j : State,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i
  cases o
  · rcases v with rfl|rfl|rfl|rfl
    · exact certified turn0 h
    · exact certified turn1 h
    · exact certified turn2 h
    · exact certified turn3 h
  · rcases v with rfl|rfl|rfl|rfl
    · exact certified cycle0 h
    · exact certified cycle1 h
    · exact certified cycle2 h
    · exact certified cycle3 h
  · rcases v with rfl|rfl|rfl|rfl
    · exact certified merge0 h
    · exact certified merge1 h
    · exact certified merge2 h
    · exact certified merge3 h

end Rule30.Watched.Control.Motion.Duet
