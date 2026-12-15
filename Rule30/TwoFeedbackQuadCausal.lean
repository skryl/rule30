import Rule30.TwoFeedbackQuadRun

/-!
A single change to the live zero flag shifts the higher bit through
all the remaining decisions. At X exhaustion this exchanges accepting
level zero with level two. Level one and three remain rejecting.
-/
namespace Rule30.Two.Feedback.Quad.Station
open Recurrent Wall

theorem count (y n : Nat) : Quad.follow y n=
    if n≤y then y-n else (4-(n-y)%4)%4 := by
  induction n generalizing y with
  | zero => simp [Quad.follow]
  | succ n ih =>
    rw [Quad.follow,ih,Quad.action]
    split <;> split <;> split <;> omega

private theorem opposite (x h : Nat) (l : Level) (ok : allowed h l) :
    Quad.follow (amount h (flipped l)) x=0 ↔ h≤x ∧ Quad.follow (amount h l) x=2 := by
  induction x generalizing h l with
  | zero =>
    rw [Quad.follow,Quad.follow]
    cases h with
    | zero => clear ok;decide +revert +kernel
    | succ h => unfold amount;omega
  | succ x ih =>
    have p : allowed h (flipped l) := by
      have e : ∀ j, low (flipped j)=low j := by decide +kernel
      unfold allowed
      rw [e]
      exact ok
    rw [Quad.follow,Quad.follow,← (balance h l ok).2.2.2.1,
      ← (balance h (flipped l) p).2.2.2.1,(swap h l false).2,
      ih _ _ ((balance h l ok).2.2.2.2 false)]
    exact and_congr (by omega) Iff.rfl

variable {r : Row} {x h d : Nat} {b : Level}

theorem Live.eventually (a : Live r x h b d) :
    detector.eventually (board r x h d) ↔ follow (amount h b) x=0 := by
  simp only [Detector.eventually,a.alarm,exists_eq_left]

theorem Live.tail (a : Live r x h b d) {n : Nat} (l : n≤x) :
    detector.eventually (run (board r x h d) (546*n)) ↔ detector.eventually (board r x h d) := by
  constructor
  · rintro ⟨t,f⟩
    exact ⟨546*n+t,by rw [run_add];exact f⟩
  · rintro ⟨t,f⟩
    have p := ((a.alarm t).mp f).1
    unfold distance cells at p
    refine ⟨t-546*n,?_⟩
    rwa [← run_add,show 546*n+(t-546*n)=t by omega]

theorem Live.edited (a : Live r (x+1) h b d) (e : Bool) :
    detector.eventually (stage r (x+1) h d e) ↔
      follow (amount (h-1) (out h b e)) x=0 := by
  rw [← (a.feedback e).eventually,← resume_row]
  constructor
  · rintro ⟨t,f⟩
    have l : 345≤t := by
      apply Nat.le_of_not_gt
      intro p
      exact a.edited_early (by unfold cells;omega) e f
    refine ⟨t-345,?_⟩
    rwa [← run_add,show 345+(t-345)=t by omega]
  · rintro ⟨t,f⟩
    exact ⟨345+t,by rw [run_add];exact f⟩

theorem Live.reverses (a : Live r (x+1) h b d) :
    detector.eventually (stage r (x+1) h d true) ↔
      h≤x+1 ∧ Quad.follow (amount h b) (x+1)=2 := by
  have g := (swap h b false).1
  rw [Bool.not_false] at g
  rw [a.edited,g,opposite _ _ _ a.next.ready.valid,Quad.follow,
    ← (balance h b a.ready.valid).2.2.2.1]
  exact and_congr (by omega) Iff.rfl

theorem Live.visit (a : Live r x h b d) (n : Nat) (l : n≤x) :
    ∃ s u, Live s (x-n) (h-n) u d ∧
      run (board r x h d) (546*n)=board s (x-n) (h-n) d ∧
      amount (h-n) u=follow (amount h b) n := by
  induction n generalizing r x h b with
  | zero => exact ⟨r,b,a,rfl,rfl⟩
  | succ n ih =>
    cases x with
    | zero => omega
    | succ x =>
      obtain ⟨s,u,p,f,g⟩ := ih a.next (by omega)
      rw [show 546*(n+1)=546+546*n by omega,run_add,lap,Nat.succ_sub_succ,
        show h-(n+1)=h-1-n by omega,follow]
      rw [(balance h b a.ready.valid).2.2.2.1] at g
      exact ⟨s,u,p,f,g⟩

def site (x h d n : Nat) := center (x-n) (h-n) d-20

def interrupt (u : Row) (x h d n : Nat) := toggle (run u (546*n+201)) (site x h d n)

private theorem alter (r : Row) (x h d : Nat) :
    toggle (run (board r x h d) 201) (center x h d-20)=stage r x h d true := by
  funext i
  unfold stage board place Quad.branch center
  rw [if_pos rfl,toggle,toggle,translate]
  by_cases l : i=6*↑(distance x h d)-20
  · rw [if_pos l,if_pos (by omega)]
  rw [if_neg l,if_neg (by omega)]

/-- Both assertions refer to absolute coordinates on one physical
execution. No packet or program bits are restored after the edit. -/
theorem Live.any_pass (a : Live r x h b d) (n : Nat) (l : n<x) :
    run (board r x h d) (546*n+201) (site x h d n)=decide (follow (amount h b) n=0) ∧
    (detector.eventually (interrupt (board r x h d) x h d n) ↔
      h≤x ∧ Quad.follow (amount h b) x=2) := by
  obtain ⟨s,u,p,f,g⟩ := a.visit n (by omega)
  let k := x-n-1
  have v : x-n=k+1 := by unfold k;omega
  rw [v] at p f
  have e : Quad.follow (amount (h-n) u) k.succ=Quad.follow (amount h b) x := by
    have f (y n i : Nat) : Quad.follow (Quad.follow y n) i=Quad.follow y (n+i) := by
      induction n generalizing y with
      | zero => rw [Quad.follow,Nat.zero_add]
      | succ n ih => rw [Quad.follow,ih,Nat.succ_add,Quad.follow]
    rw [g,f,show n+k.succ=x by omega]
  unfold interrupt site
  rw [run_add,f,v,alter,p.reverses,e]
  refine ⟨?_,and_congr (by omega) Iff.rfl⟩
  unfold board place center
  rw [translate,show 6*↑(distance (k+1) (h-n) d)-20-6*↑(distance (k+1) (h-n) d)=(-20:Int) by omega,
    (p.ready.decision false).1,g]

end Rule30.Two.Feedback.Quad.Station
