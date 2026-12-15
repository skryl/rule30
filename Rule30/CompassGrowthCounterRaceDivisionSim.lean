import Rule30.CompassGrowthCounterRaceDivisionMove

/-!
Positive physical delays for every individual machine instruction,
including both independent transfer loops and the growth suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
open Stop (detector)

variable {p s m y i : Nat} {z : Row}

theorem down_move (a : Drain p s m y z) (b : i≤y) :
    Move (Two.step (program p) (drain p y i)) (run z (downIn p s m i)) := by
  have f := drain_read a b
  have t := down_time a i
  rw [chooseDrain a b,fromDrain,f.1]
  by_cases h : i=y
  · subst i
    rw [decide_eq_true rfl,if_pos rfl]
    apply a.move (gap p s (m+y)+1) (by unfold gap finish;unfold tickAt at t;omega) (Nat.le_refl _)
    by_cases q : y=0
    · subst y
      rw [if_pos rfl,run_add];exact .more (empty a)
    rw [if_neg q,f.2 rfl]
    cases e : hit (phase y)
    · rw [if_neg (by decide),run_add]
      exact .reload (transfer a (by omega) e) a.room.1 0 (Nat.zero_le _)
    rw [if_pos rfl]
    exact .stop _ _ (a.exit ((flag a.room.1 y).trans e))
  rw [decide_eq_false h,if_neg (by decide)]
  apply a.move (tickAt p s (m+i)+1) (by omega) (by unfold gap finish tickAt visit;omega)
  by_cases q : (i+1)%13=0
  · rw [if_pos q];exact .upX a i (by omega) q
  rw [if_neg q]
  have e := Rel.down a (i+1) (by omega)
  rw [downIn,if_neg q] at e
  exact e

theorem extra_move (a : Drain p s m y z) (b : i<y) (h : (i+1)%13=0) :
    Move (Two.step (program p) (extra p y i)) (run z (tickAt p s (m+i)+1)) := by
  have r := a.room.2
  unfold visit at r
  rw [extra_step _ _ _ h]
  apply a.move (tickAt p s (m+i)+2) (by omega)
    (by unfold gap finish tickAt visit;omega)
  have e := Rel.down a (i+1) (by omega)
  rw [downIn,if_pos h] at e
  exact e

theorem back_move (a : Refill p s m y z) (u : alignment m) (b : i≤y/13) :
    Move (Two.step (program p) (back p (y/13) i)) (run z (backIn p s m y i)) := by
  have t := back_time a i
  rw [chooseRefill a b,fromRefill,refill_read a b]
  by_cases h : i=y/13
  · subst i
    rw [decide_eq_true rfl,if_pos rfl]
    apply a.move (gap p s (lastX m y)+1)
      (by unfold gap finish lastX;unfold tickAt at t;omega) (Nat.le_refl _)
    rw [run_add]
    exact .down (divide a u) 0 (Nat.zero_le _)
  rw [decide_eq_false h,if_neg (by decide)]
  apply a.move (tickAt p s (refill m y+13*i)+1) (by omega)
    (by unfold gap finish lastX tickAt visit;omega)
  exact .upY a u i (by omega)

theorem give_move (a : Refill p s m y z) (u : alignment m) (b : i<y/13) :
    Move (Two.step (program p) (give p (y/13) i)) (run z (tickAt p s (refill m y+13*i)+1)) := by
  have r := a.room.2
  unfold visit at r
  rw [give_step]
  apply a.move (tickAt p s (refill m y+13*i)+2) (by omega)
    (by unfold gap finish lastX tickAt visit;omega)
  exact .reload a u (i+1) (by omega)

theorem enter (h : Held z 6) : Visit (Beacon.small 1) (run z 10) := by
  have f : Held (run z 8) 3 := heldAfter h (by decide) 8
  exact ⟨run z 8,2,persist f,rfl,run_add z 8 2⟩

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
    | _ => cases f
  advance := by
    intro c z r f
    cases r with
    | growth s z h =>
      rw [late_step]
      exact ⟨Beacon.lag 0 s,Beacon.progress 0 s,.growth _ _ h.next,fun t _ q => h.quiet ⟨t,q⟩⟩
    | stop => exact False.elim (f rfl)
    | first x y i a b => exact first_step y a b
    | down a i b => exact down_move a b
    | upX a i b e => exact extra_move a b e
    | reload a u i b => exact back_move a u b
    | upY a u i b => exact give_move a u b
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

theorem correct (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      detector.eventually ((code p plan).row (Growth.input x y)) :=
  (simulation p).correct (launched p x y)

theorem sourceHalts (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔ x≠p ∨ Bad y :=
  (correct p x y).trans (behavior p x y)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
