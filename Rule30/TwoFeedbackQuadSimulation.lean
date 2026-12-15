import Rule30.TwoFeedbackQuadBoard

/-!
A stationary detector for a two-counter loop with a three-INC
refill branch. The high live bit is causal on all four levels.
An edit exchanges the two even terminal residues.
-/
namespace Rule30.Two.Feedback.Quad.Station
open Wall

inductive PC where
  | testX | testY | fill1 | fill2 | fill3 | checkY | sink | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .testX => .decX .testY .checkY
  | .testY => .decY .testX .fill1
  | .fill1 => .incY .fill2
  | .fill2 => .incY .fill3
  | .fill3 => .incY .testX
  | .checkY => .decY .sink .stop
  | .sink => .decY .sink .sink
  | .stop => .halt

def source (x y : Nat) : Config PC := ⟨.testX,x,y⟩

inductive View : Config PC → Row → Prop where
  | launch {r x h b d} (a : Live r x h b d) :
      View (source x (amount h b)) (board r x h d)
  | test {r x h b d} (a : Live r (x+1) h b d) :
      View ⟨.testY,x,amount h b⟩ (run (board r (x+1) h d) 1)
  | fill1 {r x d} (a : Live r (x+1) 0 0 d) :
      View ⟨.fill1,x,0⟩ (run (board r (x+1) 0 d) 201)
  | fill2 {r x d} (a : Live r (x+1) 0 0 d) :
      View ⟨.fill2,x,1⟩ (run (board r (x+1) 0 d) 202)
  | fill3 {r x d} (a : Live r (x+1) 0 0 d) :
      View ⟨.fill3,x,2⟩ (run (board r (x+1) 0 d) 203)
  | check {r h b d} (a : Live r 0 h b d) :
      View ⟨.checkY,0,amount h b⟩ (run (board r 0 h d) 1)
  | sink {u y} (a : ∀ t, ¬detector.fires (run u t)) : View ⟨.sink,0,y⟩ u
  | stop {r d} (a : Live r 0 0 0 d) : View ⟨.stop,0,0⟩ (run (board r 0 0 d) 2)

private theorem finish {c : Config PC} {u : Row} (v : View c u) (h : stopped program c) :
    detector.eventually u := by
  cases v <;> try contradiction
  rename_i r d a
  refine ⟨13*distance 0 0 d+2,?_⟩
  rw [← run_add,a.alarm]
  exact ⟨by omega,rfl⟩

private theorem small {r : Row} {x h d : Nat} {b : Level} (a : Live r x h b d)
    {t : Nat} (l : t≤546) : ¬detector.fires (run (board r x h d) t) :=
  a.early (by unfold cells;omega)

private theorem empty {h : Nat} {b : Level} (z : amount h b=0) : h=0 ∧ b=0 := by
  unfold amount at z
  exact ⟨by omega,Fin.ext (show b.val=0 by omega)⟩

theorem advance {c : Config PC} {u : Row} (v : View c u) (active : ¬stopped program c) :
    ∃ t : Nat, 0<t ∧ t≤545 ∧ View (Two.step program c) (run u t) ∧
      ∀ j<t, ¬detector.fires (run u j) := by
  cases v with
  | @launch r x h b d a =>
    refine ⟨1,by decide,by decide,?_,fun _ l => small a (by omega)⟩
    cases x with
    | zero => exact .check a
    | succ x =>
      simp only [Two.step,source,program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact .test a
  | @test r x h b d a =>
    simp only [Two.step,program]
    by_cases z : amount h b=0
    · rw [if_pos z,z]
      obtain ⟨rfl,rfl⟩ := empty z
      refine ⟨200,by decide,by decide,?_,fun _ l => ?_⟩
      · rw [← run_add]
        exact .fill1 a
      rw [← run_add]
      exact small a (by omega)
    rw [if_neg z]
    refine ⟨545,by decide,by decide,?_,fun _ l => ?_⟩
    · have p := (balance h b a.ready.valid).2.2.2.1
      rw [action,if_neg z] at p
      rw [← run_add,show (1:Nat)+545=546 by decide,lap,← p]
      exact .launch a.next
    rw [← run_add]
    exact small a (by omega)
  | @fill1 r x d a =>
    refine ⟨1,by decide,by decide,?_,fun _ l => ?_⟩
    · rw [← run_add];exact .fill2 a
    rw [← run_add]
    exact small a (by omega)
  | @fill2 r x d a =>
    refine ⟨1,by decide,by decide,?_,fun _ l => ?_⟩
    · rw [← run_add];exact .fill3 a
    rw [← run_add]
    exact small a (by omega)
  | @fill3 r x d a =>
    refine ⟨343,by decide,by decide,?_,fun _ l => ?_⟩
    · rw [← run_add,show (203:Nat)+343=546 by decide,lap]
      exact .launch a.next
    rw [← run_add]
    exact small a (by omega)
  | @check r h b d a =>
    refine ⟨1,by decide,by decide,?_,fun _ l => ?_⟩
    · rw [← run_add]
      simp only [Two.step,program]
      by_cases z : amount h b=0
      · rw [if_pos z,z]
        obtain ⟨rfl,rfl⟩ := empty z
        exact .stop a
      rw [if_neg z]
      apply View.sink
      intro t
      rw [← run_add,a.alarm]
      exact fun e => z e.2
    rw [← run_add]
    exact small a (by omega)
  | @sink u y a =>
    refine ⟨1,by decide,by decide,?_,fun j _ => a j⟩
    have f : ∀ t, ¬detector.fires (run (run u 1) t) := by
      intro t
      rw [← run_add]
      exact a _
    simp only [Two.step,program]
    split <;> exact .sink f
  | stop _ => exact False.elim (active rfl)

def simulation : Realizes program detector where
  Rel := View
  finish := finish
  advance v h := by
    obtain ⟨t,p,_,a,q⟩ := advance v h
    exact ⟨t,p,a,q⟩

theorem init (x h : Nat) (b : Bool) :
    simulation.Rel (source x (amount h (startLevel b))) (encoding.row (input x h b)) := by
  rw [launch]
  exact View.launch (compiled x h b)

theorem correct (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔
      detector.eventually (encoding.row (input x y false)) := simulation.correct (init x y false)

theorem classification (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔ y≤x ∧ (x-y)%4=0 := by
  rw [correct,launch,(compiled x y false).eventually,count]
  change (if x≤y then y-x else (4-(x-y)%4)%4)=0 ↔ _
  split <;> omega

theorem sensitive (x y n : Nat) (l : n<x) (e : (x-y)%2=0) :
    detector.eventually (interrupt (encoding.row (input x y false)) x y (padding x y) n) ↔
      y≤x ∧ ¬Halts (Two.step program) (stopped program) (source x y) := by
  rw [classification,changed_iff _ _ _ l]
  omega

end Rule30.Two.Feedback.Quad.Station
