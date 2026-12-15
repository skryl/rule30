import Rule30.DoubleTapeSealGap
import Rule30.DoubleTapeThreeEndRun

/-! An ordinary Rule 30 delimiter with a 9,292 tick exclusion interval.
After the 24 keys the final trit is erased into the western stock. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

open Three

def stop := Finish.load Safe.word 0 24
def alarm := Safe.alarm 23

variable {x y : Row} {w t : Nat} {q : Three.State}

theorem away (h : alarm.fires x) (f : Fits (run x t) (-287) 285 w)
    (v : Valid w) (le : t≤9292) : False := by
  obtain ⟨y,a,e⟩ := (Safe.hit.mp h).complete
  apply absent (a.advance (t/404)) (t:=t%404) (by omega) v
  rw [←run_add,show 404*(t/404)+t%404=t by omega]
  intro j hj
  have z := Ruler.same e t (-287+↑j-↑t) (by unfold Safe.size;omega)
  rw [frame,frame,Int.sub_add_cancel] at z
  exact z.symm.trans (f j hj)

theorem boundary (d : Three.Down x stop) (m : Three.Mode x q) : Safe.Here 23 x q := by
  have u (i n : Nat) : Pins (Finish.load Safe.word i n) (404*n) (Three.build Safe.word i n) := by
    induction n generalizing i with
    | zero => intro j lo hi;omega
    | succ n ih =>
      rw [Finish.load,Three.build,Nat.mul_succ,Nat.add_comm (404*n)]
      exact make.pins _ (ih (i+1))
  exact ⟨fun i lo hi => (d _ hi).trans ((u 0 24 _ lo hi).trans
    (tape.prefix Safe.word 0 24 _ lo hi).symm),m⟩

theorem once (d : Three.Down x stop) (m : Three.Mode x q) (t : Nat) :
    alarm.fires (run x t) ↔ t=0 ∧ q=0 := by
  have b := boundary d m
  by_cases z : t=0
  · subst t
    simpa only [run,true_and] using b.hits
  refine ⟨fun a => False.elim ?_,fun e => (z e.1).elim⟩
  have f := Safe.hit.mp a
  by_cases l : t≤9292
  · exact z (b.gap f l)
  obtain ⟨g,r,k⟩ := Finish.consume (s:=Safe.word) (n:=24) (i:=0) d m
  have e := Report.End.force f
  rw [←run_add,show t+404=404*24+(t+404-404*24) by omega,run_add] at e
  exact Finish.silent g k _ e

theorem start (d : Three.Down (run x t) stop) (m : Three.Mode (run x t) q)
    (v : t≤9292) (s : Nat) :
    alarm.fires (run x s) ↔ s=t ∧ q=0 := by
  by_cases l : s<t
  · refine ⟨fun f => False.elim ?_,fun a => False.elim (by omega)⟩
    have e := (boundary d m).first
    rw [show t=s+(t-s) by omega,run_add] at e
    have := Three.Report.gap (Safe.hit.mp f) e (by omega)
    omega
  have a := once d m (s-t)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at a
  exact a.trans (and_congr_left' (by omega))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
