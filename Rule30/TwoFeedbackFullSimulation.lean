import Rule30.TwoFeedbackFullInput
import Rule30.TwoFeedbackSimulation

/-!
The same six-instruction program, now with arbitrary natural inputs.
Source steps on the active loop have duration at most 519 ticks. The
terminal check can have a longer reporting delay. No observation
position depends on the input for the halting detector.
-/
namespace Rule30.Two.Feedback.Full
open Wall

def source (x y : Nat) : Config Parity.PC := ⟨.testX,x,y⟩

inductive View : Config Parity.PC → Row → Prop where
  | launch {r x h b d} (a : Ready r x h b d) :
      View (source x (amount h b)) (board r x h d)
  | test {r x h b d} (a : Ready r (x+1) h b d) :
      View ⟨.testY,x,amount h b⟩ (run (board r (x+1) h d) 1)
  | refill {r x d} (a : Ready r (x+1) 0 false d) :
      View ⟨.refill,x,0⟩ (run (board r (x+1) 0 d) 98)
  | check {r h b d} (a : Ready r 0 h b d) :
      View ⟨.checkY,0,amount h b⟩ (run (board r 0 h d) 1)
  | sink {u y} (a : ∀ t, ¬detector.fires (run u t)) : View ⟨.sink,0,y⟩ u
  | stop {r d} (a : Ready r 0 0 false d) : View ⟨.stop,0,0⟩ (run (board r 0 0 d) 2)

private theorem finish {c : Config Parity.PC} {u : Row} (v : View c u) (h : stopped Parity.program c) :
    detector.eventually u := by
  cases v <;> try contradiction
  rename_i r d a
  refine ⟨13*distance 0 0 d+2,?_⟩
  rw [← run_add,a.check]
  exact ⟨by omega,rfl⟩

private theorem small {r : Row} {x h d : Nat} {b : Bool} (a : Ready r x h b d)
    {t : Nat} (l : t≤520) : ¬detector.fires (run (board r x h d) t) :=
  a.early (by unfold cells;omega)

private theorem empty {h : Nat} {b : Bool} (z : amount h b=0) : h=0 ∧ b=false := by
  cases b <;> simp [amount] at * <;> omega

theorem advance {c : Config Parity.PC} {u : Row} (v : View c u) (active : ¬stopped Parity.program c) :
    ∃ t : Nat, 0<t ∧ t≤519 ∧ View (Two.step Parity.program c) (run u t) ∧
      ∀ j<t, ¬detector.fires (run u j) := by
  cases v with
  | @launch r x h b d a =>
    refine ⟨1,by decide,by decide,?_,fun _ l => small a (by omega)⟩
    cases x with
    | zero => exact .check a
    | succ x =>
      simp only [Two.step,source,Parity.program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact .test a
  | @test r x h b d a =>
    simp only [Two.step,Parity.program]
    by_cases z : amount h b=0
    · rw [if_pos z,z]
      obtain ⟨rfl,rfl⟩ := empty z
      refine ⟨97,by decide,by decide,?_,fun _ l => ?_⟩
      · rw [← run_add]
        exact .refill a
      rw [← run_add]
      exact small a (by omega)
    rw [if_neg z]
    refine ⟨519,by decide,by decide,?_,fun _ l => ?_⟩
    · have p := (balance h b).2.2
      rw [action,if_neg z] at p
      rw [← run_add,show (1:Nat)+519=520 by decide,lap,← p]
      exact .launch a.next
    rw [← run_add]
    exact small a (by omega)
  | @refill r x d a =>
    refine ⟨422,by decide,by decide,?_,fun _ l => ?_⟩
    · rw [← run_add,show (98:Nat)+422=520 by decide,lap]
      exact .launch a.next
    rw [← run_add]
    exact small a (by omega)
  | @check r h b d a =>
    refine ⟨1,by decide,by decide,?_,fun _ l => ?_⟩
    · rw [← run_add]
      simp only [Two.step,Parity.program]
      by_cases z : amount h b=0
      · rw [if_pos z,z]
        obtain ⟨rfl,rfl⟩ := empty z
        exact .stop a
      rw [if_neg z]
      apply View.sink
      intro t
      rw [← run_add,a.check]
      exact fun e => z e.2
    rw [← run_add]
    exact small a (by omega)
  | @sink u y a =>
    refine ⟨1,by decide,by decide,?_,fun j _ => a j⟩
    have f : ∀ t, ¬detector.fires (run (run u 1) t) := by
      intro t
      rw [← run_add]
      exact a _
    simp only [Two.step,Parity.program]
    split <;> exact .sink f
  | stop _ => exact False.elim (active rfl)

def simulation : Realizes Parity.program detector where
  Rel := View
  finish := finish
  advance v h := by
    obtain ⟨t,p,_,a,q⟩ := advance v h
    exact ⟨t,p,a,q⟩

theorem init (x h : Nat) (b : Bool) :
    simulation.Rel (source x (amount h b)) (encoding.row (input x h b)) := by
  rw [launch]
  exact View.launch (compiled x h b)

theorem correct (x y : Nat) :
    Halts (Two.step Parity.program) (stopped Parity.program) (source x y) ↔
      detector.eventually (encoding.row (input x y false)) := simulation.correct (init x y false)

theorem classification (x y : Nat) :
    Halts (Two.step Parity.program) (stopped Parity.program) (source x y) ↔ y≤x ∧ (x-y)%2=0 := by
  rw [correct,launch,(compiled x y false).eventually,follow_zero]
  rfl

theorem sensitive (x y n : Nat) (l : n<x) :
    detector.eventually (interrupt (encoding.row (input x y false)) x y (padding x y) n) ↔
      y≤x ∧ ¬Halts (Two.step Parity.program) (stopped Parity.program) (source x y) := by
  rw [correct]
  exact (changed x y false n l).2

end Rule30.Two.Feedback.Full
