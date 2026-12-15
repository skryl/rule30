import Rule30.CompassGrowthCounterRaceCancelMachine

/-!
One source instruction per positive physical delay. On equality
the two zeroes are followed by INC X and alternating transfers
without reinitializing the board.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Stop (detector)
open Beacon (Task)

def beginAt : Nat → Nat
  | 0 => 0
  | i+1 => meet i+1

theorem lagY (i : Nat) : beginAt i<meet i := by
  cases i with
  | zero => decide
  | succ i => rw [beginAt,meet,meet];unfold base;omega

inductive Rel : State → Row → Prop where
  | first (x y i : Nat) (a : i≤x) (b : i≤y) :
      Rel (initial (x-i) (y-i)) (run (seed x y) (beginAt i))
  | second (x y i : Nat) (a : i≤x) (b : i≤y) :
      Rel (other (x-i) (y-i-1) (decide (i=y))) (observed x y i)
  | upper (x y : Nat) (l : y<x) :
      Rel (done (x-y-1) 0) (run (seed x y) (meet y+1))
  | lower (x y : Nat) (l : x<y) :
      Rel (done 0 (y-x-1)) (run (seed x y) (meet x+1))
  | tie (x : Nat) : Rel bonus (run (seed x x) (meet x+1))
  | growth (s : Task) (z : Row) (h : Visit s z) : Rel (late s) z

def simulation : Two.Realizes program detector where
  Rel := Rel
  finish := by
    intro c z r f
    cases r with
    | growth s z h => exact False.elim (live s f)
    | upper x y l =>
      exact ⟨22,by rw [←run_add];exact (Stop.fires _).mpr (yWins l).1⟩
    | lower x y l =>
      exact ⟨33,by rw [←run_add];exact (Stop.fires _).mpr (xWins l).1⟩
    | _ => cases f
  advance := by
    intro c z r f
    cases r with
    | growth s z h =>
      rw [late_step]
      exact ⟨Beacon.lag 0 s,Beacon.progress 0 s,.growth _ _ h.next,fun t _ q => h.quiet ⟨t,q⟩⟩
    | upper | lower => exact False.elim (f rfl)
    | first x y i a b =>
      have h := lagY i
      rw [←chooseY a b,branchY,(yGate a b).1]
      refine ⟨meet i-beginAt i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt h)]
        exact .second _ _ _ a b
      intro t ht u
      rw [←run_add,Stop.fires] at u
      unfold meet base at ht h
      exact safe (by unfold meet base;omega) (by unfold meet base;omega) u
    | second x y i a b =>
      rw [←chooseX a b,branchX,(xGate a b).1,(over a b).2,observed]
      refine ⟨1,by decide,?_,?_⟩
      · rw [←run_add]
        by_cases e : i=x
        · subst i
          rw [decide_eq_true rfl,if_pos rfl]
          by_cases g : x=y
          · subst y
            rw [decide_eq_true rfl,if_pos rfl]
            exact .tie _
          rw [decide_eq_false g,if_neg (by decide)]
          exact .lower _ _ (by omega)
        rw [decide_eq_false e,if_neg (by decide)]
        by_cases g : i=y
        · subst i
          rw [decide_eq_true rfl,if_pos rfl,Nat.sub_self,Nat.zero_sub]
          exact .upper _ _ (by omega)
        rw [decide_eq_false g,if_neg (by decide),Nat.sub_sub,Nat.sub_sub]
        exact .first _ _ (i+1) (by omega) (by omega)
      intro t ht u
      rw [←run_add,Stop.fires] at u
      exact safe (by unfold meet base;omega) (by unfold meet base;omega) u
    | tie x =>
      rw [afterBonus]
      refine ⟨1,by decide,?_,?_⟩
      · rw [←run_add];exact .growth _ _ (enter x)
      intro t _ u
      exact silent x ⟨meet x+1+t,by rw [run_add];exact u⟩

theorem starts (x y : Nat) : simulation.Rel (initial x y) (seed x y) :=
  Rel.first x y 0 (Nat.zero_le _) (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
