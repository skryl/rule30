import Rule30.DoubleRelayFerryInput

/-!
Each positive pair uses two decrements. On the first unmatched unit
the comparison selects one of two increment instructions. Thereafter
each transfer alternates a decrement and an increment. An isolated
change of the increment selector starts a legal alternate source run.
-/
namespace Rule30.Two.Ferry
open Recurrent Feedback.Wall
open Feedback (input)
open Choice (board center distance time)

inductive View : Config PC → Row → Prop where
  | start {r n j g d} (a : Ready r n j g d) :
      View (j.source g) (board r n d)
  | compare {r n x y g d} (a : Ready r n (.pair x y) g d) :
      View (second x y g) (run (board r n d) 5)
  | pay {r n j g d} (a : Ready r (n+1) j g d) (p : j.pays=true) (f : Bool) :
      View (j.due (receiver (payRow r n d f) (center (n+1) d))) (payRow r n d f)
  | stop {r j d} (a : Ready r 0 j false d) :
      View (j.finish false) (run (board r 0 d) 8)
  | sink {z q} (a : ¬detector.eventually z) : View ⟨.sink,0,q⟩ z

variable {r z : Row} {j : Job} {n d : Nat} {g : Bool} {q : Config PC}

theorem Ready.done (a : Ready r 0 j g d) :
    View (j.finish g) (run (board r 0 d) 8) := by
  cases g
  · exact View.stop a
  apply View.sink
  rintro ⟨t,h⟩
  rw [← run_add,a.alarm,j.empty _ a.exactSize.symm] at h
  exact Bool.noConfusion h.2

private theorem finish (v : View q z) (h : stopped program q) : detector.eventually z := by
  cases v with
  | @start _ _ j g _ _ => cases g <;> cases j <;> contradiction
  | @compare _ _ x y g _ _ => cases g <;> cases x <;> cases y <;> contradiction
  | @pay r n j g d a p f => cases e : receiver (payRow r n d f) (center (n+1) d) <;> rw [e] at h <;> contradiction
  | sink => contradiction
  | @stop r j d a =>
    have := a.space.long
    refine ⟨time 0 d-8,?_⟩
    rw [← run_add,a.alarm,j.empty _ a.exactSize.symm]
    exact ⟨by unfold Choice.time distance;omega,rfl⟩

private theorem small (a : Ready r n j g d) {t : Nat} (l : t<8) :
    ¬detector.fires (run (board r n d) t) := by
  rw [a.alarm]
  have := a.space.long
  unfold Choice.time distance
  omega

theorem View.step (v : View q z) (h : ¬stopped program q) :
    ∃ t : Nat, 0<t ∧ t≤1035 ∧ View (Two.step program q) (run z t) ∧
      ∀ i<t, ¬detector.fires (run z i) := by
  cases v with
  | @start r n j g d a =>
    cases j with
    | pair x y => exact ⟨5,by decide,by decide,.compare a,fun _ l => small a (by omega)⟩
    | send k u =>
      have e : n=k := a.exactSize
      subst n
      cases k with
      | zero => rw [Job.send_end];exact ⟨8,by decide,by decide,a.done,fun _ => small a⟩
      | succ k =>
        rw [Job.send_one]
        refine ⟨524,by decide,by decide,?_,fun _ l => a.early (by omega)⟩
        have w := View.pay a rfl false
        rw [(a.chosen false).2.2,Bool.xor_false] at w
        exact w
  | @compare r n x y g d a =>
    have e : n=max x y := a.exactSize
    cases n with
    | zero =>
      obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
      rw [terminal]
      refine ⟨3,by decide,by decide,?_,?_⟩
      · rw [← run_add];exact a.done
      intro i l;rw [← run_add];exact small a (by omega)
    | succ n =>
      by_cases b : x=0 ∨ y=0
      · rw [unpaired _ _ _ (by omega) b]
        refine ⟨519,by decide,by decide,?_,?_⟩
        · have w := View.pay a (decide_eq_true b) false
          rw [(a.chosen false).2.2,Bool.xor_false] at w
          rw [← run_add];exact w
        intro i l;rw [← run_add];exact a.early (by omega)
      obtain ⟨x,rfl⟩ : ∃ k, x=k+1 := ⟨x-1,by omega⟩
      obtain ⟨y,rfl⟩ : ∃ k, y=k+1 := ⟨y-1,by omega⟩
      rw [ordinary]
      refine ⟨1035,by decide,by decide,?_,?_⟩
      · rw [← run_add,show 5+1035=1040 by decide,Choice.turn]
        exact View.start a.next
      intro i l;rw [← run_add];exact a.early (by omega)
  | @pay r n j g d a p f =>
    rw [j.paid _ p]
    refine ⟨516,by decide,by decide,?_,a.safePay f⟩
    rw [resume];exact .start (a.afterPay f)
  | stop _ => exact False.elim (h rfl)
  | sink a =>
    rw [Ferry.sink]
    refine ⟨1,by decide,by decide,View.sink ?_,fun i _ p => a ⟨i,p⟩⟩
    rintro ⟨t,e⟩;rw [← run_add] at e;exact a ⟨_,e⟩

def simulation : Realizes program detector where
  Rel := View
  finish := finish
  advance v h := by
    obtain ⟨t,l,_,w,u⟩ := v.step h
    exact ⟨t,l,w,u⟩

theorem init (x y : Nat) (g : Bool) :
    simulation.Rel ((Job.pair x y).source g) (encoding.row (input x y g)) := by
  rw [launch]
  exact View.start (compiled x y g)

theorem correct (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Job.pair x y).source g) ↔
      detector.eventually (encoding.row (input x y g)) := simulation.correct (init x y g)

theorem classification (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Job.pair x y).source g) ↔
      x<y ∨ x=y ∧ g=decide (x%2=1) := by
  simp only [correct,Detector.eventually,pulse,exists_eq_left]

end Rule30.Two.Ferry
