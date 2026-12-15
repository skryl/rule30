import Rule30.TwoFeedbackFull

/-!
Causal effect on the fixed detector for two unbounded counters. If
h≤X, changing the computed Y-zero flag on any pass reverses whether
the detector ever fires. If h>X, neither run can exhaust Y.
-/
namespace Rule30.Two.Feedback.Full
open Recurrent Wall

theorem follow_zero (y x : Nat) : follow y x=0 ↔ y≤x ∧ (x-y)%2=0 := by
  induction x generalizing y with
  | zero => rw [follow];omega
  | succ x ih =>
    rw [follow,ih,action]
    split <;> omega

private theorem opposite (x h : Nat) (b : Bool) :
    follow (amount h (!b)) x=0 ↔ h≤x ∧ ¬follow (amount h b) x=0 := by
  rw [follow_zero,follow_zero]
  cases b <;> simp [amount] <;> omega

variable {r : Row} {x h d : Nat} {b : Bool}

theorem Ready.eventually (a : Ready r x h b d) :
    detector.eventually (board r x h d) ↔ follow (amount h b) x=0 := by
  simp only [Detector.eventually,a.alarm,exists_eq_left]

theorem Ready.tail (a : Ready r x h b d) {n : Nat} (l : n≤x) :
    detector.eventually (run (board r x h d) (520*n)) ↔ detector.eventually (board r x h d) := by
  constructor
  · rintro ⟨t,f⟩
    exact ⟨520*n+t,by rw [run_add];exact f⟩
  · rintro ⟨t,f⟩
    have p := ((a.alarm t).mp f).1
    unfold distance Pad.width cells at p
    refine ⟨t-520*n,?_⟩
    rwa [← run_add,show 520*n+(t-520*n)=t by omega]

theorem Ready.edited (a : Ready r (x+1) h b d) (e : Bool) :
    detector.eventually (stage r (x+1) h d e) ↔
      follow (amount (h-1) (written (decide (h=0)) b e)) x=0 := by
  rw [← (a.feedback e).eventually,← resume_row]
  constructor
  · rintro ⟨t,f⟩
    have l : 422≤t := by
      apply Nat.le_of_not_gt
      intro p
      exact a.edited_early (by unfold cells;omega) e f
    refine ⟨t-422,?_⟩
    rwa [← run_add,show 422+(t-422)=t by omega]
  · rintro ⟨t,f⟩
    exact ⟨422+t,by rw [run_add];exact f⟩

theorem Ready.reverses (a : Ready r (x+1) h b d) :
    detector.eventually (stage r (x+1) h d true) ↔
      h≤x+1 ∧ ¬detector.eventually (board r (x+1) h d) := by
  have g := (Feedback.reverses (decide (h=0)) b false).2
  rw [Bool.not_false] at g
  rw [a.edited,g,opposite,a.eventually,follow,← (balance h b).2.2]
  exact and_congr (by omega) Iff.rfl

theorem Ready.visit (a : Ready r x h b d) (n : Nat) (l : n≤x) :
    ∃ s u, Ready s (x-n) (h-n) u d ∧
      run (board r x h d) (520*n)=board s (x-n) (h-n) d ∧
      amount (h-n) u=follow (amount h b) n := by
  induction n generalizing r x h b with
  | zero => exact ⟨r,b,a,rfl,rfl⟩
  | succ n ih =>
    cases x with
    | zero => omega
    | succ x =>
      obtain ⟨s,u,p,f,g⟩ := ih a.next (by omega)
      rw [show 520*(n+1)=520+520*n by omega,run_add,lap,Nat.succ_sub_succ,
        show h-(n+1)=h-1-n by omega,follow]
      rw [(balance h b).2.2] at g
      exact ⟨s,u,p,f,g⟩

def site (x h d n : Nat) := center (x-n) (h-n) d+25

def interrupt (u : Row) (x h d n : Nat) := toggle (run u (520*n+98)) (site x h d n)

private theorem alter (r : Row) (x h d : Nat) :
    toggle (run (board r x h d) 98) (center x h d+25)=stage r x h d true := by
  funext i
  unfold stage board place branch center
  rw [if_pos rfl,toggle,toggle,translate]
  by_cases l : i=6*↑(distance x h d)+25
  · rw [if_pos l,if_pos (by omega)]
  rw [if_neg l,if_neg (by omega)]

/-- Both assertions refer to absolute coordinates on one physical
execution. No packet or program bits are restored after the edit. -/
theorem Ready.any_pass (a : Ready r x h b d) (n : Nat) (l : n<x) :
    run (board r x h d) (520*n+98) (site x h d n)=decide (follow (amount h b) n=0) ∧
    (detector.eventually (interrupt (board r x h d) x h d n) ↔
      h≤x ∧ ¬detector.eventually (board r x h d)) := by
  obtain ⟨s,u,p,f,g⟩ := a.visit n (by omega)
  let k := x-n-1
  have v : x-n=k+1 := by unfold k;omega
  rw [v] at p f
  have e := a.tail (n:=n) (by omega)
  rw [f] at e
  unfold interrupt site
  rw [run_add,f,v,alter,p.reverses,e]
  refine ⟨?_,and_congr (by omega) Iff.rfl⟩
  unfold board place center
  rw [translate,show 6*↑(distance (k+1) (h-n) d)+25-6*↑(distance (k+1) (h-n) d)=(25:Int) by omega,
    (p.decision false).1,g]

end Rule30.Two.Feedback.Full
