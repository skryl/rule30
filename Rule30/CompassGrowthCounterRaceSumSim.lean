import Rule30.CompassGrowthCounterRaceSumReturn

/-!
All inputs, both adjustment branches, the entire continuing
growth trajectory and every ordinary tick between instructions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Stop (detector)

def simulation (p : Nat) : Two.Realizes (program p) detector where
  Rel := Rel p
  finish := by
    intro c z r f
    cases r with
    | growth s z h => exact False.elim (live p s f)
    | stop x y h => exact h
    | down a i b =>
      simp only [Two.stopped,drain] at f
      split at f <;> cases f
    | reload a h q i b =>
      simp only [Two.stopped,back] at f
      split at f <;> cases f
    | tune a h q i b =>
      rw [Two.stopped,instruction p b] at f
      split at f <;> cases f
    | _ => cases f
  advance := by
    intro c z r f
    cases r with
    | growth s z h =>
      rw [late_step]
      exact ⟨Beacon.lag 0 s,Beacon.progress 0 s,.growth _ _ h.next,fun t _ q => h.quiet ⟨t,q⟩⟩
    | stop => exact False.elim (f rfl)
    | first x y i a b => exact firstStep y a b
    | down a i b => exact downStep a b
    | upX a i b e => exact extraStep a b e
    | reload a h q i b => exact backStep a h q b
    | upY a h q i b => exact giveStep a h q b
    | tune a h q i b => exact tuneStep a h q b
    | more h =>
      rw [afterBonus]
      refine ⟨9,by decide,?_,?_⟩
      · rw [←run_add];exact .growth _ _ (enter h)
      intro t _ q
      rw [←run_add,Stop.fires] at q
      exact (heldAfter h (by decide) _).1.quiet (by decide) (by unfold color;omega) q

theorem launched (p x y : Nat) :
    (simulation p).Rel (test p 0 x y) ((code p plan).row (Growth.input x y)) := by
  rw [encoded _ _ _ _ (planned p y)]
  exact Rel.first x y 0 (Nat.zero_le _) (Nat.zero_le _)

theorem realizes (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      detector.eventually ((code p plan).row (Growth.input x y)) :=
  (simulation p).correct (launched p x y)

theorem outcome (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      x≠p ∨ Hot (2+y) (y/13) :=
  (realizes p x y).trans (behavior p x y)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
