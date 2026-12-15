import Rule30.CompassGrowthCounterRaceFeedbackMachine

/-!
Each comparison and drain instruction is realized by a positive
number of ordinary CA steps. The stopped states retain the correct
registers. The downstream increment lands on a growth visit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Stop (detector)
open Beacon (Task)

def beginY (p : Nat) : Nat → Nat
  | 0 => meet p+1
  | i+1 => visit p i+1

theorem lag (p i : Nat) : beginY p i<visit p i := by
  cases i with
  | zero => rw [beginY];unfold meet visit;omega
  | succ i => rw [beginY];unfold visit;omega

theorem safeX {p x i : Nat} (y : Nat) (a : i≤p) (b : i≤x) (t : Nat) (h : t≤meet i) :
    ¬detector.fires (run (board p x y) t) := by
  have g : t≤meet p := by unfold meet base at *;omega
  rw [Stop.fires,obscured _ _ _ (by omega)]
  exact safe g (by unfold meet base at *;omega)

theorem safeY (p y t : Nat) (h : t≤visit p y) :
    ¬detector.fires (run (board p p y) t) := by
  rw [Stop.fires]
  rcases Nat.lt_or_eq_of_le h with q|rfl
  · exact clear p y t q
  exact (atProbe p y).dark (k:=0) (by decide)

inductive Rel (p : Nat) : State p → Row → Prop where
  | first (x y i : Nat) (a : i≤p) (b : i≤x) :
      Rel p (test p i (x-i) y) (run (board p x y) (beginAt i))
  | second (y i : Nat) (a : i≤y) :
      Rel p (drain p i (y-i)) (run (board p p y) (beginY p i))
  | high (x y : Nat) (l : p<x) :
      Rel p (done p (x-p-1) y) (run (board p x y) (meet p+1))
  | low (x y : Nat) (l : x<p) :
      Rel p (done p 0 y) (run (board p x y) (meet x+1))
  | exit (y : Nat) (e : send (phase y)=true) :
      Rel p (done p 0 0) (run (board p p y) (visit p y+1))
  | more (y : Nat) (e : send (phase y)=false) :
      Rel p (bonus p) (run (board p p y) (visit p y+1))
  | growth (s : Task) (z : Row) (h : Visit s z) : Rel p (late p s) z

theorem check_step {p x i : Nat} (y : Nat) (a : i≤p) (b : i≤x) :
    Rel p (Two.step (program p) (test p i (x-i) y)) (run (board p x y) (meet i+1)) := by
  have f := compareRead (y:=y) a b
  rw [←chooseX a b,branchX,f.1,f.2.1]
  by_cases e : i=x
  · subst i
    rw [decide_eq_true rfl,if_pos rfl]
    by_cases g : x=p
    · subst x
      rw [decide_eq_true rfl,if_pos rfl]
      exact .second y 0 (Nat.zero_le _)
    rw [decide_eq_false g,if_neg (by decide)]
    exact .low x y (by omega)
  rw [decide_eq_false e,if_neg (by decide)]
  by_cases g : i=p
  · subst i
    rw [decide_eq_true rfl,if_pos rfl]
    exact .high x y (by omega)
  rw [decide_eq_false g,if_neg (by decide),Nat.sub_sub]
  exact .first x y (i+1) (by omega) (by omega)

theorem drain_step (p : Nat) {y i : Nat} (a : i≤y) :
    Rel p (Two.step (program p) (drain p i (y-i))) (run (board p p y) (visit p i+1)) := by
  have f := raw p y a
  rw [←chooseY p a,branchY,f.1]
  by_cases e : i=y
  · subst i
    rw [decide_eq_true rfl,if_pos rfl,(f.2.2 rfl).1]
    cases g : send (phase y)
    · exact .more _ g
    exact .exit _ g
  rw [decide_eq_false e,if_neg (by decide),Nat.sub_sub]
  exact .second y (i+1) (by omega)

def simulation (p : Nat) : Two.Realizes (program p) detector where
  Rel := Rel p
  finish := by
    intro c z r f
    cases r with
    | growth s z h => exact False.elim (live p s f)
    | low x y l =>
      refine ⟨22,?_⟩
      rw [←run_add,show meet x+1+22=meet x+23 by omega]
      exact (Stop.fires _).mpr (missLow l).1
    | high x y l =>
      refine ⟨33,?_⟩
      rw [←run_add,show meet p+1+33=meet p+34 by omega]
      exact (Stop.fires _).mpr (missHigh l).1
    | exit y e =>
      refine ⟨19,?_⟩
      rw [←run_add,show visit p y+1+19=visit p y+20 by omega]
      exact (Stop.fires _).mpr (hot p y e).1
    | _ => cases f
  advance := by
    intro c z r f
    cases r with
    | growth s z h =>
      rw [late_step]
      exact ⟨Beacon.lag 0 s,Beacon.progress 0 s,.growth _ _ h.next,fun t _ q => h.quiet ⟨t,q⟩⟩
    | high | low | exit => exact False.elim (f rfl)
    | first x y i a b =>
      have h := lagY i
      refine ⟨meet i+1-beginAt i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (by omega)];exact check_step _ a b
      intro t ht
      rw [←run_add]
      exact safeX y a b _ (by omega)
    | second y i a =>
      have h := lag p i
      refine ⟨visit p i+1-beginY p i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (by omega)];exact drain_step _ a
      intro t ht
      rw [←run_add]
      exact safeY p y _ (by unfold visit at *;omega)
    | more y e =>
      rw [afterBonus]
      refine ⟨20,by decide,?_,?_⟩
      · rw [←run_add,show visit p y+1+20=finish p y+10 by unfold finish;omega]
        exact .growth _ _ (enter p y e)
      intro t _ u
      exact cold p y e ⟨visit p y+1+t,by rw [run_add];exact u⟩

theorem starts (p x y : Nat) : (simulation p).Rel (test p 0 x y) (board p x y) :=
  Rel.first x y 0 (Nat.zero_le _) (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
