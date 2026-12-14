import Rule30.DuetPulse

namespace Rule30.Watched.Control.Motion.Duet.Sync

set_option maxHeartbeats 180000000
set_option maxRecDepth 24000

private theorem swap0 : test .swap 0 21=true := by decide +kernel
private theorem swap1 : test .swap 1 21=true := by decide +kernel
private theorem swap2 : test .swap 2 12=true := by decide +kernel
private theorem swap3 : test .swap 3 21=true := by decide +kernel

private theorem fold0 : test .fold 0 13=true := by decide +kernel
private theorem fold1 : test .fold 1 6=true := by decide +kernel
private theorem fold2 : test .fold 2 10=true := by decide +kernel
private theorem fold3 : test .fold 3 13=true := by decide +kernel

theorem sound_key {x : Nat} {i : State} (h : Holds x i) (k : Key) :
    legal (block k) x=true ∧ Holds (result (block k) x) (transform k i) := by
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 :=
    (show ∀ j : State,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i
  cases k
  · exact correct h .cycle
  · rcases v with rfl|rfl|rfl|rfl
    · exact holds swap0 h
    · exact holds swap1 h
    · exact holds swap2 h
    · exact holds swap3 h
  · rcases v with rfl|rfl|rfl|rfl
    · exact holds fold0 h
    · exact holds fold1 h
    · exact holds fold2 h
    · exact holds fold3 h

end Rule30.Watched.Control.Motion.Duet.Sync
