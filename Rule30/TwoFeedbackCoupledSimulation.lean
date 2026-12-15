import Rule30.TwoFeedbackCoupledProgram

/-!
One instruction at a time. Every decrement, including the debit of
two temporary X units and the final Y test, has a positive duration.
-/
namespace Rule30.Two.Feedback.Coupled
open Quad Quad.Station Recurrent Wall

theorem advance {c : Config PC} {u : Row} (v : View c u) (active : ¬stopped program c) :
    ∃ t : Nat, 0<t ∧ t≤456 ∧ View (Two.step program c) (run u t) ∧
      ∀ j<t, ¬detector.fires (run u j) := by
  cases v with
  | @launch r n h l d a =>
    refine ⟨90,by decide,by decide,?_,fun _ i => a.early (by unfold cells;omega)⟩
    cases f : high l with
    | false =>
      simp [Two.step,state,program,X,f]
      cases n with
      | zero => exact .check a f
      | succ n =>
        have g := View.test a
        rw [f] at g
        exact g
    | true =>
      simp [Two.step,state,program,X,f]
      exact .trim a f
  | trim a f =>
    refine ⟨1,by decide,by decide,?_,fun _ i => early a (by omega)⟩
    rw [← run_add]
    simp [Two.step,program]
    exact .last a f
  | @last r n h l d a f =>
    refine ⟨1,by decide,by decide,?_,fun _ i => early a (by omega)⟩
    rw [← run_add]
    cases n with
    | zero =>
      apply View.sink
      intro t
      rw [← run_add]
      exact mute a (.inl f) _
    | succ n =>
      have g := View.test a
      rw [f] at g
      simp [Two.step,program]
      exact g
  | @test r n h l d a =>
    have p := (write h l a.ready.valid false).2
    have g := launch_next a
    by_cases z : Y h l=0
    · have i := View.give a z
      cases f : high l <;>
        simp only [starts,trial,Two.step,program,f,z,if_true,Bool.false_eq_true,if_false] at i ⊢
      · refine ⟨111,by decide,by decide,?_,fun _ w => early a (by omega)⟩
        rw [← run_add]; exact i
      · refine ⟨109,by decide,by decide,?_,fun _ w => early a (by omega)⟩
        rw [← run_add]; exact i
    cases f : high l with
    | false =>
      simp [z,f] at p
      simp [p,consume,z,X] at g
      refine ⟨456,by decide,by decide,?_,fun _ w => early a (by simp [trial];omega)⟩
      rw [← run_add]
      simp [Two.step,starts,program,z,trial]
      exact g
    | true =>
      simp [z,f] at p
      have i := View.pay a p
      simp only [consume,if_neg z] at i
      refine ⟨110,by decide,by decide,?_,fun _ w => early a (by simp [trial];omega)⟩
      rw [← run_add]
      simp [Two.step,starts,program,z,trial]
      exact i
  | @give r n h l d a z =>
    have p := (write h l a.ready.valid false).2
    cases f : high l with
    | false =>
      simp [z,f] at p
      have i := View.pay a p
      simp [consume,z] at i
      refine ⟨1,by decide,by decide,?_,fun _ w => early a (by omega)⟩
      rw [← run_add]
      exact i
    | true =>
      simp [z,f] at p
      have i := launch_next a
      simp [p,z,X,consume] at i
      refine ⟨345,by decide,by decide,?_,fun _ w => early a (by omega)⟩
      rw [← run_add]
      exact i
  | pay a p =>
    refine ⟨1,by decide,by decide,?_,fun _ w => early a (by omega)⟩
    rw [← run_add]
    exact .pay2 a p
  | pay2 a p =>
    have i := launch_next a
    simp [p,X] at i
    refine ⟨343,by decide,by decide,?_,fun _ w => early a (by omega)⟩
    rw [← run_add]
    exact i
  | @check r h l d a f =>
    refine ⟨6,by decide,by decide,?_,fun _ w => early a (by omega)⟩
    rw [← run_add]
    by_cases z : Y h l=0
    · have j : h=0 := by unfold Y at z;omega
      subst h
      have g : ∀ b, high b=false → Y 0 b=0 → b=0 := by decide
      have : l=0 := g l f z
      subst l
      exact .stop a
    simp only [Two.step,program,if_neg z]
    apply View.sink
    intro t
    rw [← run_add]
    exact mute a (.inr z) _
  | @sink u y s =>
    refine ⟨1,by decide,by decide,?_,fun _ _ => s _⟩
    have g : ∀ t, ¬detector.fires (run (run u 1) t) := by
      intro t
      rw [← run_add]
      exact s _
    simp only [Two.step,program]
    split <;> exact .sink g
  | stop _ => exact False.elim (active rfl)

private theorem finish {c : Config PC} {u : Row} (v : View c u) (halt : stopped program c) :
    detector.eventually u := by
  cases v with
  | @launch r n h l d a =>
    cases k : high l <;> simp [stopped,state,k,program] at halt
  | @test r n h l d a =>
    cases k : high l <;> simp [stopped,starts,k,program] at halt
  | @give r n h l d a z =>
    cases k : high l <;> simp [stopped,k,program] at halt
  | @stop r d a =>
    refine ⟨13*distance 0 0 d+4-96,?_⟩
    rw [← run_add,a.alarm]
    exact ⟨by unfold distance cells;omega,rfl⟩
  | _ => contradiction

def simulation : Realizes program detector where
  Rel := View
  finish := finish
  advance v h := by
    obtain ⟨t,p,_,a,q⟩ := advance v h
    exact ⟨t,p,a,q⟩

theorem init (x y : Nat) :
    simulation.Rel (source x y) (Station.encoding.row (input x y false)) := by
  rw [Station.launch]
  simpa [state,source,X,Y,startLevel,high,low] using View.launch (Station.compiled x y false)

theorem correct (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔
      detector.eventually (Station.encoding.row (input x y false)) := simulation.correct (init x y)

theorem classification (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔ y≤x ∧ (x-y)%4=0 := by
  rw [correct,Station.launch,(Station.compiled x y false).eventually,Station.count]
  change (if x≤y then y-x else (4-(x-y)%4)%4)=0 ↔ _
  split <;> omega

theorem sensitive (x y n : Nat) (l : n<x) (e : (x-y)%2=0) :
    detector.eventually (interrupt (Station.encoding.row (input x y false)) x y (padding x y) n) ↔
      y≤x ∧ ¬Halts (Two.step program) (stopped program) (source x y) := by
  rw [classification,changed_iff _ _ _ l]
  omega

end Rule30.Two.Feedback.Coupled
