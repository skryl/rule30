import Rule30.ForwardLoomEmptySensor

/-! One fixed absolute alarm for ordinary tape exhaustion. Each
generated pair in the displayed family has a physical phase bit
whose loss changes the eventual answer. -/
namespace Rule30.ForwardLoom.PairRead.Empty
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State build applyTo)

def edit (u v : Word) :=
  Copy.flip (run (row (input (u++v))) (clock u v)) (sensor u v)

theorem trialEq (u v : Word) : edit u v=trial (build (prior u v)) (build (after v)) .second := by
  obtain ⟨a,b,e⟩ := raw u v
  rw [edit,sensor,row,encoding,Switch.encoded,a,b,e];rfl

theorem diagnostic (u v : Word) :
    Prefix.alarm.eventually (edit u v) ↔ ¬done (input (u++v)) := by
  have h : (prior u v).foldl applyTo .second≠.first := by
    rw [carried,balance];split <;> decide
  rw [trialEq,trialResult _ _ _ (lead v) (by rw [Switch.effect];exact h),
    Switch.effect,Switch.effect,alternate _ h,done,source,decompose,List.foldl_append,
    initial,beginPhase]
  rfl

theorem witnesses (u v : Word) :
    let inputWord := input (u++v)
    let c := iterateSource CTS.next (CTS.initial prog inputWord) (time u v)
    c.tape=copies zero (weight v)++unit ∧
    run (row inputWord) (clock u v) (sensor u v)=decide (c.phase.val=2) ∧
    (Prefix.alarm.eventually (row inputWord) ↔ done inputWord) ∧
    (Prefix.alarm.eventually (edit u v) ↔ ¬done inputWord) := by
  dsimp only
  rw [generated,sensorValue]
  refine ⟨rfl,?_,exact _,diagnostic _ _⟩
  rw [generation,cfg,slot]
  split
  · rename_i h
    rw [decide_eq_true h];rfl
  rename_i h
  rw [decide_eq_false h];rfl

theorem terminal (w : Word) :
    let c := iterateSource CTS.next (CTS.initial prog (input w)) (time w [])
    c.tape=unit ∧
    (weight w%2=0 → c=cycle 0 ∧ iterateSource CTS.next c 4=c) ∧
    (weight w%2=1 → CTS.halted (iterateSource CTS.next c 4)) := by
  have a := generated w []
  rw [List.append_nil] at a
  dsimp only
  rw [a,generation,slot]
  refine ⟨rfl,?_,?_⟩
  · intro h
    rw [if_pos h]
    exact ⟨rfl,returnCycle 0⟩
  intro h
  rw [if_neg (by omega)]
  rfl

end Rule30.ForwardLoom.PairRead.Empty
