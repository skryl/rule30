import Rule30.TwoFeedbackCoupledSimulation

/-!
At a chosen active return, flip the raw X-credit enable. The final
X test six ticks before the final Y test is reversed. Every physical
time and site below is measured on the stationary board.
-/
namespace Rule30.Two.Feedback.Coupled
open Quad Quad.Station Recurrent Wall

def probe (n h d : Nat) := center n h d+53

private theorem translated (r : Row) (n h d t : Nat) :
    run (board r n h d) t (probe n h d)=run r t 53 := by
  unfold board place
  rw [translate]
  unfold probe center
  congr 1
  omega

theorem direct {r : Row} {n h d : Nat} {l : Level} (a : Live r n h l d) :
    run (board r n h d) 90 (probe n h d)=decide (X n l=0) ∧
    run (board r n h d) 96 (probe n h d)=decide (Y h l=0) := by
  rw [translated,translated]
  exact ⟨(tests a.ready).1,(tests a.ready).2.2⟩

private theorem turns (r : Row) (n h d k : Nat) (p : k≤n) :
    run (board r n h d) (546*k)=board (frame r (42*k)) (n-k) (h-k) d := by
  induction k generalizing r n h with
  | zero => simp [frame_zero,run]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show 546*(k+1)=546+546*k by omega,run_add,lap,ih _ _ _ (by omega),
        show 42*(k+1)=42+42*k by omega,frame_add,show h-(k+1)=h-1-k by omega]
      rw [Nat.succ_sub_succ]

private theorem splice (r : Row) (n h d : Nat) :
    toggle (run (board r n h d) 201) (center n h d-20)=stage r n h d true := by
  funext i
  unfold stage board place Quad.branch center
  rw [if_pos rfl,toggle,toggle,translate]
  by_cases l : i=6*↑(distance n h d)-20
  · rw [if_pos l,if_pos (by omega)]
  rw [if_neg l,if_neg (by omega)]

private theorem after {r : Row} {n h d : Nat} {l : Level} (a : Live r (n+1) h l d) :
    run (stage r (n+1) h d true) (345+546*n+90) (probe 0 (h-1-n) d) =
    !run (board r (n+1) h d) (546+546*n+90) (probe 0 (h-1-n) d) := by
  rw [run_add,run_add,resume_row,turns _ _ _ _ _ (by omega),Nat.sub_self,translated,
    run_add,run_add,lap,turns _ _ _ _ _ (by omega),Nat.sub_self,translated,← Quad.ordinary]
  exact final_test a

theorem redirects {r : Row} {x y d : Nat} {l : Level} (a : Live r x y l d)
    (k : Nat) (p : k<x) :
    run (interrupt (board r x y d) x y d k) (345+546*(x-k-1)+90) (probe 0 (y-x) d) =
    !run (board r x y d) (546*x+90) (probe 0 (y-x) d) := by
  obtain ⟨s,u,q,f,_⟩ := a.visit k (by omega)
  have e : x-k=x-k-1+1 := by omega
  rw [e] at q f
  rw [interrupt,Station.site,run_add _ (546*k),e,Nat.add_sub_cancel,f,splice,show 546*x+90=546*k+(546+546*(x-k-1)+90) by omega,
    run_add _ (546*k),f,show y-x=y-k-1-(x-k-1) by omega]
  exact after q

/-- A change to the conditional credit changes the terminal X test.
At equal physical time, the actual Y test is identical. -/
theorem intervention (x y k : Nat) (p : k<x) :
    let u := Station.encoding.row (input x y false)
    let d := padding x y
    let v := interrupt u x y d k
    let j := probe 0 (y-x) d
    let t := 345+546*(x-k-1)
    run v (t+90) j=(!run u (546*x+90) j) ∧
    run v (t+96) j=run u (546*x+96) j := by
  dsimp only
  rw [Station.launch]
  have a := Station.compiled x y false
  refine ⟨redirects a k p,?_⟩
  obtain ⟨s,u,q,f,_⟩ := a.visit k (by omega)
  have e : x-k=x-k-1+1 := by omega
  rw [e] at q f
  rw [interrupt,Station.site,run_add _ (546*k),e,Nat.add_sub_cancel,f,splice,show 546*x+96=546*k+(546+546*(x-k-1)+96) by omega,
    run_add _ (546*k),f,show y-x=y-k-1-(x-k-1) by omega,
    run_add,run_add,resume_row,turns _ _ _ _ _ (by omega),Nat.sub_self,
    run_add _ (546+_),run_add _ 546,lap,turns _ _ _ _ _ (by omega),Nat.sub_self,← Quad.ordinary]
  obtain ⟨b,v,w,g,_⟩ := later q (x-k-1) (Nat.le_refl _)
  rw [Nat.sub_self] at v w
  rw [(direct w).2,(direct v).2,g]

end Rule30.Two.Feedback.Coupled
