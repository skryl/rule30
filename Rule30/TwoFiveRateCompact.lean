import Rule30.TwoFiveRateRead

/-!
The shorter guard from the replay is enough whenever its strip
test passes. A separate exclusion test on each suffix is unnecessary.
-/
namespace Rule30.Two.Feedback.Five.Rate
open Recurrent Recurrent.Line Wall

theorem suffix {f : Device} {b : Bool} {k : Nat} (a : (launch b f).Clear k) :
    f.Clear k := by
  let d := launch b f
  let x := d.seed k 2
  have g : ((Device.ask b).seq f).Live x (Seal.tape (Line.clock k stripe)) 2 :=
    Device.start d k 2
  have r := (a.1.other g.base)
  have t : Routing.Op.LeftEq (frame x 3) (f.strip k) := g.split.2.base
  refine ⟨Guard.Clear.other ?_ (fun i h => (t i h).symm),a.2⟩
  rw [launch_width] at r
  refine ⟨by have y := r.room;omega,?_⟩
  intro n p z
  apply r.absent (39+n) (by omega)
  intro j i h
  have c := z (j+18) (by omega) (by omega)
  unfold frame at c
  rw [translate,← run_add,show j+18-6*↑(3:Nat)=j by omega] at c
  rw [show stripe j=stripe (j+18) by
    unfold stripe
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)]
  exact c

def sample (x y k : Nat) (edit : Bool) :=
  picked ((device x y).placed k 2) k (device x y) edit

theorem tested {x y k : Nat} (a : (device x y).Clear k) (edit : Bool) :
    run ((device x y).placed k 2) 9 (origin (device x y) k-1)=decide (y=0) ∧
    Forward (run (sample x y k edit) 30) k (inventory x (y-1)) x (rate y edit) ∧
    ∀ t, detector.fires (run (sample x y k edit) t) ↔
      9+t=date (device x y) k ∧ totalY x y edit%2=0 := by
  have c : (body x (y-1)).Clear k := suffix (b:=decide (y≠0)) a
  obtain ⟨p,f,z⟩ := mount (decide (y≠0)) (body x (y-1)) k edit a c
  have e : date (device x y) k=39+date (body x (y-1)) k := by
    rw [date,device,launch_width,date]
    omega
  refine ⟨p.trans (by simp),⟨Nat.le_add_right _ _,Nat.le_refl _,f⟩,?_⟩
  intro t
  by_cases g : t<30
  · exact iff_of_false (z t g) (by omega)
  have h := f.signal (t-30)
  change detector.fires (run (run (sample x y k edit) 30) _) ↔ _ at h
  rw [← run_add,show 30+(t-30)=t by omega,body,outcome,total] at h
  rw [h,e]
  exact and_congr (by unfold body;omega) Iff.rfl

end Rule30.Two.Feedback.Five.Rate
