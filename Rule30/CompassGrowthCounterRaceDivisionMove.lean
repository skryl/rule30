import Rule30.CompassGrowthCounterRaceDivisionGate

/-!
The source relation retains a gate witness for every step of a
drain and refill. A successful last decrement hands its actual
board to the next gate. No new input is inserted during a run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
open Stop (detector)
open Beacon (Task)

inductive Rel (p : Nat) : State p → Row → Prop where
  | first (x y i : Nat) (a : i≤p) (b : i≤x) :
      Rel p (test p i (x-i) y) (run (board p x (plan y)) (beginAt i))
  | down {s m y : Nat} {z : Row} (a : Drain p s m y z) (i : Nat) (b : i≤y) :
      Rel p (drain p y i) (run z (downIn p s m i))
  | upX {s m y : Nat} {z : Row} (a : Drain p s m y z) (i : Nat) (b : i<y) (c : (i+1)%13=0) :
      Rel p (extra p y i) (run z (tickAt p s (m+i)+1))
  | reload {s m y : Nat} {z : Row} (a : Refill p s m y z) (u : alignment m)
      (i : Nat) (b : i≤y/13) :
      Rel p (back p (y/13) i) (run z (backIn p s m y i))
  | upY {s m y : Nat} {z : Row} (a : Refill p s m y z) (u : alignment m)
      (i : Nat) (b : i<y/13) :
      Rel p (give p (y/13) i) (run z (tickAt p s (refill m y+13*i)+1))
  | stop (x y : Nat) {z : Row} (a : detector.eventually z) : Rel p (done p x y) z
  | more {z : Row} (h : Held z 6) : Rel p (bonus p) (run z 1)
  | growth (s : Task) (z : Row) (h : Visit s z) : Rel p (late p s) z

def Move {p : Nat} (c : State p) (z : Row) :=
  ∃ d : Nat,0<d ∧ Rel p c (run z d) ∧ ∀ i<d,¬detector.fires (run z i)

variable {p s m n i x y : Nat} {ns : List Nat} {z : Row}

theorem Gate.move (a : Gate p s m n ns z) {c : State p} {u : Nat} (v : Nat)
    (l : u<v) (b : v≤gap p s n+1) (r : Rel p c (run z v)) : Move c (run z u) := by
  refine ⟨v-u,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (by omega)];exact r
  intro k h
  rw [←run_add]
  exact a.safe (by omega)

theorem first_step (y : Nat) (a : i≤p) (b : i≤x) :
    Move (Two.step (program p) (test p i (x-i) y)) (run (board p x (plan y)) (beginAt i)) := by
  have h := lagY i
  refine ⟨meet i+1-beginAt i,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (by omega),chooseX a b,branchX,
      (compareRead _ a b).1,(compareRead _ a b).2.1]
    by_cases e : i=x
    · subst i
      rw [decide_eq_true rfl,if_pos rfl]
      by_cases g : x=p
      · subst x
        rw [decide_eq_true rfl,if_pos rfl,run_add]
        exact .down (start p y) 0 (Nat.zero_le _)
      rw [decide_eq_false g,if_neg (by decide)]
      refine .stop _ _ ⟨22,?_⟩
      rw [←run_add,show meet x+1+22=meet x+23 by omega]
      exact (Stop.fires _).mpr (low _ (by omega)).1
    rw [decide_eq_false e,if_neg (by decide)]
    by_cases g : i=p
    · subst i
      rw [decide_eq_true rfl,if_pos rfl]
      refine .stop _ _ ⟨33,?_⟩
      rw [←run_add,show meet p+1+33=meet p+34 by omega]
      exact (Stop.fires _).mpr (high _ (by omega)).1
    rw [decide_eq_false g,if_neg (by decide),Nat.sub_sub]
    exact .first x y (i+1) (by omega) (by omega)
  intro t l
  rw [←run_add]
  exact Cascade.safe _ a b (by omega)

def fromDrain (p y i : Nat) (w : Row) : State p :=
  if zero w then (if i=0 then bonus p else
    if stop w then done p (i/13) 0 else back p (i/13) 0)
  else if (i+1)%13=0 then extra p y i else drain p y (i+1)

def fromRefill (p q i : Nat) (w : Row) :=
  if zero w then drain p q 0 else give p q i

theorem chooseDrain (a : Drain p s m y z) (b : i≤y) :
    Two.step (program p) (drain p y i)=fromDrain p y i (run z (tickAt p s (m+i))) := by
  have f := drain_read a b
  simp only [down_step _ _ _ b,fromDrain,f.1,decide_eq_true_eq]
  by_cases e : i=y
  · rw [if_pos e,if_pos e,f.2 e]
  rw [if_neg e,if_neg e]

theorem chooseRefill (a : Refill p s m y z) (b : i≤y/13) :
    Two.step (program p) (back p (y/13) i)=
      fromRefill p (y/13) i (run z (tickAt p s (refill m y+13*i))) := by
  simp only [back_step _ _ _ b,fromRefill,refill_read a b,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
