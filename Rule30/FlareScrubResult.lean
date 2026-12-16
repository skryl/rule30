import Rule30.FlareScrubSignal

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
open Repeat (loop tape date ongoing marked firstSteps)

theorem afterSpill (t : Nat) : history true false (5+t)=run drop t := by
  rw [restored]
  simp [history,show ¬5+t<5 by omega]

theorem beforeChild (l : Bool) (t : Nat) (s : t<9) :
    history l true t=history l false t := by
  simp [history,show ¬9≤t by omega]

theorem editAt (l : Bool) (t : Nat) :
    history l true (9+t)=run (Copy.flip (history l false 9) 183) t := by
  rw [follows l _ (by omega),Nat.add_sub_cancel_left];rfl

theorem exchange (i : Int) : history true false 5 i=
    if i<(sender false true).tap 2+5 then run (seed false false) 5 i
    else run (seed false true) 5 i := by
  rw [spilled,drop,childRay];rfl

theorem combined :
    (∀ i, history true false 5 i≠history false false 5 i ↔ 175≤i ∧ i<179) ∧
    (∀ t, history true false (5+t)=run drop t) ∧
    (∀ t, history true true (9+t)=run (Copy.flip (run drop 4) 183) t) ∧
    (∀ l, sees (history l false) 379 ∧ ∀ t<379, ¬sees (history l false) t) ∧
    (∀ l t, ¬sees (history l true) t) :=
  ⟨removed,afterSpill,fun t => by rw [editAt,←afterSpill],received,noReport⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
