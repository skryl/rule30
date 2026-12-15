import Rule30.TwoFeedbackParity

/-!
Every pass sends the Y-zero decision to the next Y register. Compare
ordinary Rule 30 with one changed cell on any pass. The stationary
literal detector fires in exactly one of the two executions.
-/
namespace Rule30.Two.Feedback.Parity
open Wall Recurrent

def result (x : Nat) (b : Bool) := b ^^ decide (x%2=1)

theorem next_result (x : Nat) (b : Bool) : result (x+1) b=result x (!b) := by
  have d : (x+1)%2=1 ↔ ¬x%2=1 := by omega
  simp only [result,d,decide_not]
  cases b <;> cases decide (x%2=1) <;> rfl

theorem different (x : Nat) (b : Bool) : result x (!b)=(!result x b) := by
  unfold result
  cases b <;> cases decide (x%2=1) <;> rfl

variable {r : Row} {x : Nat} {b : Bool}

theorem Ready.endgame (a : Ready r 0 b) (t : Nat) :
    detector.fires (run (board r 0) t) ↔ t=4 ∧ b=false := by
  have d : board r 0=r := by funext i;simp [board,place]
  rw [d]
  exact exact_time a t

theorem Ready.alarm (a : Ready r x b) (t : Nat) :
    detector.fires (run (board r x) t) ↔ t=572*x+4 ∧ result x b=false := by
  induction x generalizing r b t with
  | zero =>
    rw [a.endgame]
    simp [result]
  | succ x ih =>
    by_cases l : t<572
    · exact iff_of_false (a.early l) (by omega)
    rw [show t=572+(t-572) by omega,run_add,lap,ih a.next,next_result]
    exact and_congr (by omega) Iff.rfl

theorem Ready.after_edit (a : Ready r (x+1) b) (e : Bool) (t : Nat) :
    detector.fires (run (decideAt r (x+1) e) t) ↔
      t=572*(x+1) ∧ result x ((!b) ^^ e)=false := by
  by_cases l : t<568
  · exact iff_of_false (a.edited_early e l) (by omega)
  rw [show t=568+(t-568) by omega,run_add,returned,(a.feedback e).alarm]
  exact and_congr (by omega) Iff.rfl

theorem Ready.reversed (a : Ready r (x+1) b) :
    detector.eventually (decideAt r (x+1) true) ↔ ¬detector.eventually (board r (x+1)) := by
  simp only [Detector.eventually,a.after_edit,a.alarm,exists_eq_left,Bool.xor_true,
    Bool.not_not,next_result,different]
  cases result x b <;> simp

theorem Ready.visit (a : Ready r x b) (n : Nat) (h : n≤x) :
    ∃ s : Row, Ready s (x-n) (result n b) ∧ run (board r x) (572*n)=board s (x-n) := by
  induction n generalizing x r b with
  | zero =>
    have d : result 0 b=b := by cases b <;> rfl
    rw [d]
    exact ⟨r,a,rfl⟩
  | succ n ih =>
    cases x with
    | zero => omega
    | succ x =>
      rw [show 572*(n+1)=572+572*n by omega,run_add,lap,Nat.succ_sub_succ,next_result]
      exact ih a.next (by omega)

/-- The interrupted execution is defined in absolute space-time,
without passing any new data to Rule 30 after the one change. -/
def interrupt (u : Row) (x n : Nat) :=
  toggle (run u (572*n+4)) (center (x-n)+72)

theorem Ready.any_pass (a : Ready r x b) (n : Nat) (h : n<x) :
    run (board r x) (572*n+4) (center (x-n)+72)=(!result n b) ∧
    (detector.eventually (interrupt (board r x) x n) ↔ ¬detector.eventually (board r x)) := by
  obtain ⟨s,v,f⟩ := a.visit n (by omega)
  let k := x-n-1
  have e : x-n=k+1 := by unfold k;omega
  rw [e] at v f
  have u : detector.eventually (board r x) ↔ detector.eventually (board s (k+1)) := by
    constructor
    · rintro ⟨t,l⟩
      have j := (a.alarm t).mp l
      refine ⟨t-572*n,?_⟩
      rwa [← f,← run_add,show 572*n+(t-572*n)=t by omega]
    · rintro ⟨t,l⟩
      exact ⟨572*n+t,by rw [run_add,f];exact l⟩
  have g : interrupt (board r x) x n=decideAt s (k+1) true := by
    rw [interrupt,run_add,f,e,← actual]
    funext i
    have d := (altered s (k+1) i)
    rw [toggle]
    split
    · rename_i l
      have j := d.mpr l
      cases p : decideAt s (k+1) true i <;> cases q : decideAt s (k+1) false i <;>
        simp [p,q] at j ⊢
    · rename_i l
      exact (Classical.byContradiction (fun j => l (d.mp j))).symm
  rw [run_add,f,e,g,v.reversed,u]
  exact ⟨v.test.2.2.2,Iff.rfl⟩

end Rule30.Two.Feedback.Parity
