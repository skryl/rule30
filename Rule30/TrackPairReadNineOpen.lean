import Rule30.TrackPairReadNineSound

/-! Open three sites farther east than the original one-bit trial.
The same one of the three alignments still succeeds. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Single (span depth finish Begins tape mark)
open TrackFlag.Walk (date valid wins)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {e t : Nat} {w : Word}

theorem shifted (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (Single.ray p e)=true) :
    tape p w e (Single.ray p e+3)=true := by
  let r := Single.ray p e
  have x := Single.previous a g h r (by unfold r;omega) (by unfold r Single.ray;omega)
  have y := Single.previous a g h (r+1) (by unfold r;omega) (by unfold r Single.ray;omega)
  change tape p w e r=true at v
  rw [v] at x
  have c : tape p w e (r+1)=false ∧ tape p w e (r+2)=false := by simpa [localRule] using x
  rw [c.1,show r+1+1=r+2 by omega,c.2,show r+1+2=r+3 by omega] at y
  simpa [localRule,r] using y

theorem quiet (g : valid p e) (h : wins p w e) (l : date p e≤t) (b : t+1<finish p e) :
    view p ((Queue.code p).row w) t=false := by
  rw [atRay (through g (by omega) (by omega))]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  apply TrackFlag.Walk.before
  intro i a y
  rw [Single.reset g h i (by omega),frame]
  apply ((panel p).e.start.after 1).2
  change _<(0:Int)-_
  unfold finish at b
  unfold Single.ray depth at y
  omega

theorem openMark (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (Single.ray p e)=true) :
    mark (view p ((Queue.code p).row w)) (date p e-2) := by
  have b := room p e
  have u : date p e+6≤finish p e := by unfold finish span;omega
  have z := shifted a g h v
  have x := Single.previous a g h (Single.ray p e+2) (by omega)
    (by unfold Single.ray depth span;omega)
  rw [show Single.ray p e+2+1=Single.ray p e+3 by omega,z] at x
  have y : tape p w e (Single.ray p e+2)=false := by simpa [localRule] using x
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · rw [show date p e-2-2=date p e-4 by omega,atRay (before ..)]
    exact Single.atHigh a g h _ z (by omega) (by unfold Single.ray depth span;omega)
  · rw [show date p e-2-1=date p e-3 by omega,atRay (through g (by omega) (by omega))]
    exact y
  · rw [atRay (through g (by omega) (by omega)),show date p e-2=date p e-3+1 by omega,
      TrackFlag.Walk.update]
    exact Single.previous a g h _ (by omega) (by unfold Single.ray depth span;omega)
  · rw [show date p e-2+1=date p e-1 by omega,atRay (through g (by omega) (by omega)),
      Single.seed g h _ (by omega),TrackFlag.Walk.west _ _ (by unfold Single.ray depth span;omega)]
  rw [Nat.sub_add_cancel (by omega : 2≤date p e)]
  exact quiet g h (by omega) (by omega)

end Rule30.TrackPairRead.Nine
