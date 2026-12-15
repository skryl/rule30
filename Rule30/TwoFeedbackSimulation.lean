import Rule30.TwoFeedbackParityInput

/-!
Ordinary DECJZ and INC with an unbounded X and a one-bit Y. At X
exhaustion, test Y once more and enter either HALT or an infinite
loop. Each instruction has positive physical duration. The detector
requires no clock, origin correction or phase information.
-/
namespace Rule30.Two.Feedback.Parity
open Wall

inductive PC where
  | testX | testY | refill | checkY | sink | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .testX => .decX .testY .checkY
  | .testY => .decY .testX .refill
  | .refill => .incY .testX
  | .checkY => .decY .sink .stop
  | .sink => .decY .sink .sink
  | .stop => .halt

def source (x : Nat) (b : Bool) : Config PC := ⟨.testX,x,b.toNat⟩

inductive View : Config PC → Row → Prop where
  | launch {r x b} (a : Ready r x b) : View (source x b) (board r x)
  | test {r x b} (a : Ready r (x+1) b) :
      View ⟨.testY,x,b.toNat⟩ (run (board r (x+1)) 3)
  | refill {r x} (a : Ready r (x+1) false) :
      View ⟨.refill,x,0⟩ (run (board r (x+1)) 4)
  | check {r b} (a : Ready r 0 b) : View ⟨.checkY,0,b.toNat⟩ (run (board r 0) 3)
  | sink {u} (a : ∀ t, ¬detector.fires (run u t)) : View ⟨.sink,0,0⟩ u
  | stop {u} (a : detector.fires u) : View ⟨.stop,0,0⟩ u

private theorem finish {c : Config PC} {u : Row} (v : View c u) (h : stopped program c) :
    detector.eventually u := by
  cases v <;> try contradiction
  exact ⟨0,by assumption⟩

theorem advance {c : Config PC} {u : Row} (v : View c u) (h : ¬stopped program c) :
    ∃ t : Nat, 0<t ∧ t≤569 ∧ View (Two.step program c) (run u t) ∧
      ∀ j<t, ¬detector.fires (run u j) := by
  cases v with
  | @launch r x b a =>
    refine ⟨3,by decide,by decide,?_,fun j l f => ?_⟩
    · cases x with
      | zero => exact .check a
      | succ x =>
        simp only [Two.step,source,program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        exact .test a
    have p := ((a.alarm j).mp f).1
    omega
  | @test r x b a =>
    cases b with
    | false =>
      refine ⟨1,by decide,by decide,?_,fun j l => ?_⟩
      · rw [← run_add]
        exact .refill a
      rw [← run_add]
      exact a.early (by omega)
    | true =>
      refine ⟨569,by decide,by decide,?_,fun j l => ?_⟩
      · rw [← run_add,show (3:Nat)+569=572 by decide,lap]
        exact .launch a.next
      rw [← run_add]
      exact a.early (by omega)
  | @refill r x a =>
    refine ⟨568,by decide,by decide,?_,fun j l => ?_⟩
    · rw [← run_add,show (4:Nat)+568=572 by decide,lap]
      exact .launch a.next
    rw [← run_add]
    exact a.early (by omega)
  | @check r b a =>
    refine ⟨1,by decide,by decide,?_,fun j l => ?_⟩
    · rw [← run_add]
      cases b with
      | false => exact .stop ((a.endgame 4).mpr ⟨rfl,rfl⟩)
      | true =>
        apply View.sink
        intro t
        rw [← run_add,a.endgame]
        simp
    rw [← run_add,a.endgame]
    omega
  | @sink u a =>
    refine ⟨1,by decide,by decide,View.sink ?_,fun j _ => a j⟩
    intro t
    rw [← run_add]
    exact a _
  | stop _ => exact False.elim (h rfl)

def simulation : Realizes program detector where
  Rel := View
  finish := finish
  advance v h := by
    obtain ⟨t,p,_,a,q⟩ := advance v h
    exact ⟨t,p,a,q⟩

theorem init (x : Nat) (b : Bool) : simulation.Rel (source x b) (encoding.row (input x b)) := by
  rw [launch]
  exact View.launch (compiled x b)

theorem correct (x : Nat) (b : Bool) :
    Halts (Two.step program) (stopped program) (source x b) ↔
      detector.eventually (encoding.row (input x b)) := simulation.correct (init x b)

/-- Both halting and nonhalting outcomes are sensitive to every
physical decision. The counterfactual changes the one flag only. -/
theorem sensitive (x : Nat) (b : Bool) (n : Nat) (h : n<x) :
    detector.eventually (interrupt (encoding.row (input x b)) x n) ↔
      ¬Halts (Two.step program) (stopped program) (source x b) := by
  rw [correct]
  exact (changes_outcome x b n h).2

end Rule30.Two.Feedback.Parity
