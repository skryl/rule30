import Rule30.DoubleRelayChoiceDecode
import Rule30.DoubleRelayChoiceClear

/-!
Instruction-level realization of the selector loop. A lap has four
distinct source checkpoints at offsets 0,5,6,7. A nonterminal launch
is followed by the next one exactly 1040 ticks later. The stop
detector is fixed for both choices of the initial label.
-/
namespace Rule30.Two.Choice
open Recurrent Feedback.Wall
open Feedback (input)

inductive View : Config PC → Row → Prop where
  | start {r n x y g d} (a : Ready r n x y g d) :
      View (entry x y g) (board r n d)
  | test {r n x y g d} (a : Ready r n x y g d) :
      View (head x y g) (run (board r n d) 5)
  | consume {r n x y g d} (a : Ready r n x y g d) :
      View (spare x y g) (run (board r n d) 6)
  | pay {r n x y g d} (a : Ready r n x y g d) :
      View (other x y g) (run (board r n d) 7)
  | stop {r d} (a : Ready r 0 0 0 false d) :
      View ⟨.stop,0,0⟩ (run (board r 0 d) 8)
  | sink {z} (a : ¬detector.eventually z) : View ⟨.sink,0,0⟩ z

variable {r z : Row} {x y n d : Nat} {g : Bool} {q : Config PC}

theorem View.decoded (v : View q z) (h : q.pc≠.stop) (b : q.pc≠.sink) :
    ∃ c, decode z c=q := by
  cases v with
  | start a => exact ⟨_,a.recover.1⟩
  | test a => exact ⟨_,a.recover.2.1⟩
  | consume a => exact ⟨_,a.recover.2.2.1⟩
  | pay a => exact ⟨_,a.recover.2.2.2⟩
  | stop _ => contradiction
  | sink _ => contradiction

private theorem small (a : Ready r n x y g d) {t : Nat} (h : t<8) :
    ¬detector.fires (run (board r n d) t) := by
  rw [a.alarm]
  have := a.space.long
  unfold time distance
  omega

private theorem finish (v : View q z) (h : stopped program q) : detector.eventually z := by
  cases v with
  | @start _ _ _ _ g _ _ => cases g <;> contradiction
  | @test _ _ _ _ g _ _ => cases g <;> contradiction
  | @consume _ _ _ _ g _ _ => cases g <;> contradiction
  | @pay _ _ _ _ g _ _ => cases g <;> contradiction
  | sink _ => contradiction
  | @stop r d a =>
    have := a.space.long
    refine ⟨time 0 d-8,?_⟩
    rw [← run_add,a.endClock]
    exact ⟨by unfold time distance;omega,rfl⟩

theorem View.step (v : View q z) (h : ¬stopped program q) :
    ∃ t : Nat, 0<t ∧ t≤1033 ∧ View (Two.step program q) (run z t) ∧
      ∀ i<t, ¬detector.fires (run z i) := by
  cases v with
  | start a =>
    rw [issue]
    exact ⟨5,by decide,by decide,.test a,fun _ h => small a (by omega)⟩
  | test a =>
    rw [tested]
    refine ⟨1,by decide,by decide,?_,?_⟩
    · rw [← run_add];exact .consume a
    intro i hi;rw [← run_add];exact small a (by omega)
  | consume a =>
    rw [spent]
    refine ⟨1,by decide,by decide,?_,?_⟩
    · rw [← run_add];exact .pay a
    intro i hi;rw [← run_add];exact small a (by omega)
  | @pay r n x y g d a =>
    have b := a.exactSize
    cases n with
    | succ n =>
      rw [advance _ _ _ (by omega)]
      refine ⟨1033,by decide,by decide,?_,?_⟩
      · rw [← run_add,show 7+1033=1040 by decide,turn];exact .start a.next
      intro i hi;rw [← run_add];exact a.early (by omega)
    | zero =>
      obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := ⟨by omega,by omega⟩
      refine ⟨1,by decide,by decide,?_,?_⟩
      · rw [← run_add]
        cases g
        · exact .stop a
        apply View.sink
        rintro ⟨t,e⟩
        rw [← run_add,a.endClock] at e
        exact Bool.noConfusion e.2
      intro i hi;rw [← run_add];exact small a (by omega)
  | stop _ => exact False.elim (h rfl)
  | sink a =>
    refine ⟨1,by decide,by decide,View.sink ?_,fun i _ p => a ⟨i,p⟩⟩
    rintro ⟨t,e⟩
    rw [← run_add] at e
    exact a ⟨_,e⟩

def simulation : Realizes program detector where
  Rel := View
  finish := finish
  advance v h := by
    obtain ⟨t,p,_,a,q⟩ := v.step h
    exact ⟨t,p,a,q⟩

theorem init (x y : Nat) (g : Bool) :
    simulation.Rel (entry x y g) (encoding.row (input x y g)) := by
  rw [launch]
  exact View.start (compiled x y g)

theorem correct (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) (entry x y g) ↔
      detector.eventually (encoding.row (input x y g)) := simulation.correct (init x y g)

theorem classification (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) (entry x y g) ↔
      x<y ∨ x=y ∧ g=decide (x%2=1) := by
  rw [correct,launch]
  exact (compiled x y g).eventually

end Rule30.Two.Choice
