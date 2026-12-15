import Rule30.TwoFiveRateProgram

/-!
Each DEC or INC gets its own positive duration. The same stationary
detector observes the normal orbit and the complete continuation after
the optional single-site intervention.
-/
namespace Rule30.Two.Feedback.Five.Rate

theorem advance {c : Config PC} {v : Row} (h : View c v) (active : ¬stopped program c) :
    ∃ t : Nat, 0<t ∧ t≤52 ∧ View (Two.step program c) (run v t) ∧
      ∀ j<t, ¬detector.fires (run v j) := by
  cases h with
  | start x y =>
    refine ⟨39,by decide,by decide,?_,fun _ i => (launch_ready x y).early (by omega)⟩
    have q := entered x y false
    rw [normal] at q
    cases y with
    | zero => exact q
    | succ y =>
      simp [Two.step,source,program]
      exact q
  | @down v k w n b a =>
    cases n with
    | zero =>
      refine ⟨52,by decide,by decide,?_,fun _ i => a.ready.early (by omega)⟩
      have g := View.up a.cross
      rw [up,show w.total b=amount b w.base w.extra from rfl,Nat.sub_self] at g
      cases b <;> simpa [Two.step,program,down,current,weight,Stock.total,amount] using g
    | succ n =>
      refine ⟨5,by decide,by decide,?_,fun _ i => a.ready.early (by omega)⟩
      simp [Two.step,program,down]
      exact .credit a
  | @credit v k w n b a =>
    cases b with
    | false =>
      refine ⟨47,by decide,by decide,?_,fun j i => ?_⟩
      · rw [← run_add];exact credit a
      rw [← run_add];exact a.ready.early (by omega)
    | true =>
      refine ⟨1,by decide,by decide,?_,fun j i => ?_⟩
      · rw [← run_add];exact .extra a
      rw [← run_add];exact a.ready.early (by omega)
  | extra a =>
    refine ⟨46,by decide,by decide,?_,fun j i => ?_⟩
    · rw [← run_add];exact credit a
    rw [← run_add];exact a.ready.early (by omega)
  | @up v k w m e b p a =>
    refine ⟨5,by decide,by decide,?_,fun j i => a.ready.early (by omega)⟩
    by_cases z : amount b m e=0
    · simp only [Two.step,program,up,if_pos z,z,Nat.sub_zero]
      exact exit a z
    simp only [Two.step,program,up,if_neg z]
    exact .restore a z
  | restore a l =>
    refine ⟨47,by decide,by decide,?_,fun j i => ?_⟩
    · rw [← run_add];exact restore a l
    rw [← run_add];exact a.ready.early (by omega)
  | sink a =>
    refine ⟨1,by decide,by decide,.sink ?_,fun j _ => a j⟩
    intro t
    rw [← run_add]
    exact a _
  | stop _ => exact False.elim (active rfl)

def simulation : Realizes program detector where
  Rel := View
  finish h z := by
    cases h with
    | stop a => exact a
    | _ => contradiction
  advance h z := by
    obtain ⟨t,p,_,a,q⟩ := advance h z
    exact ⟨t,p,a,q⟩

theorem init (x y : Nat) :
    simulation.Rel (source x y) (encoding.row (Feedback.input x y false)) := by
  rw [loaded]
  exact View.start x y

theorem correct (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔
      detector.eventually (encoding.row (Feedback.input x y false)) :=
  simulation.correct (init x y)

theorem classification (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔
      if y=0 then x%2=0 else y%2=1 := by
  rw [correct,loaded]
  simp only [Detector.eventually,pulse,exists_eq_left]
  cases y <;> simp [totalY,rate,weight,amount] <;> omega

theorem redirected (x y : Nat) (e : Bool) :
    Halts (Two.step program) (stopped program) ⟨.transfer (rate y e),x,y-1⟩ ↔
      detector.eventually (cut x y e) := by
  have u := simulation.correct (c:=⟨.transfer (rate y e),x,y-1⟩)
    (x:=entry x y e) (entered x y e)
  rw [u]
  constructor
  · rintro ⟨t,f⟩
    exact ⟨30+t,by rw [run_add];exact f⟩
  rintro ⟨t,f⟩
  have l : 30≤t := Nat.le_of_not_gt (fun l => (opening x y e).2.2 t l f)
  refine ⟨t-30,?_⟩
  rw [entry,← run_add,show 30+(t-30)=t by omega]
  exact f

end Rule30.Two.Feedback.Five.Rate
