import Rule30.CompassBellCrestTempoFieldCarryRecurReplay

/-! The stationary column is controlled at every tick, including
the gaps left open by the temporal word test, when comparing two
turns that use the same unread western continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Routing.Op (LeftEq)

def gap (t : Nat) := t=9228 ∨ t=9230 ∨ t=9232
instance (t : Nat) : Decidable (gap t) := by unfold gap;infer_instance

variable {x y z : Row} {a b c : Bool} {t : Nat}

theorem Guard.armed (h : Guard x (Oak.drive.make y) a) :
    Rearm.Armed (view x (-Rearm.pin 1)) 1 := by
  have z : LeftEq x (Rearm.tile (Ash.command true) y) := h.1
  have q := (Rearm.tile.load z h.2.2).1
  have f : Rearm.align x (Ash.command true)=view x (-Rearm.pin 1) := by
    funext i
    exact congrArg x (Int.add_comm i _)
  rw [f] at q
  exact q

theorem Guard.common (g : Guard x (Oak.drive.make z) a)
    (h : Guard y (Oak.drive.make z) b) (l : t≤140037) :
    run x t (-23)≠run y t (-23) ↔ Ash.pulse t ∧ a≠b := by
  have s := Ash.synchronized g.armed h.armed (t:=t) (fun i hi =>
    (g.1 (-Rearm.pin 1+i) (by omega)).trans (h.1 _ (by omega)).symm) (by omega)
  have r := Ash.synchronized h.armed g.armed (t:=t) (fun i hi =>
    (h.1 (-Rearm.pin 1+i) (by omega)).trans (g.1 _ (by omega)).symm) (by omega)
  have p : -Rearm.pin 1+Ash.probe 1= -23 := by unfold Ash.probe;omega
  have u : -Rearm.pin 1+Rearm.pin 1=0 := by omega
  rw [Fir.view_run,Fir.view_run,view,view,view,p,u,g.2.1] at s
  rw [Fir.view_run,Fir.view_run,view,view,view,p,u,h.2.1] at r
  by_cases d : Ash.pulse t
  · rw [if_pos d] at s r
    rw [s,r]
    simp [d]
  rw [if_neg d] at s
  simp [s,d]

theorem early (g : LeftEq x (cover b z)) (h : LeftEq y (cover b z)) (l : t≤9184) :
    run x t Oak.station=run y t Oak.station := by
  by_cases p : t<1670
  · exact light_cone (fun i _ hi => (g i (by unfold Oak.station at hi;omega)).trans
      (h i (by unfold Oak.station at hi;omega)).symm)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  have m : run (exitAt x) n (-7537)=run (exitAt y) n (-7537) :=
    light_cone (fun i _ hi => ((transmitted g).1 i (by omega)).trans
      ((transmitted h).1 i (by omega)).symm)
  rw [exitAt,exitAt,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add] at m
  exact m

theorem compare (g : LeftEq x (cover c (Oak.drive.make z)))
    (h : LeftEq y (cover c (Oak.drive.make z))) (l : t<period) :
    run x t Oak.station≠run y t Oak.station ↔ gap t ∧ x 0≠y 0 := by
  by_cases p : t<9184
  · rw [early g h (by omega)]
    simp [show ¬gap t by unfold gap;omega]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  have m := (emitted g).common (emitted h) (t:=u) (by unfold period at l;omega)
  rw [out,out,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add] at m
  have d : Ash.pulse u ↔ gap (9184+u) := by unfold Ash.pulse gap;omega
  have e (a b c : Bool) : result a c≠result b c ↔ a≠b := by
    cases a <;> cases b <;> cases c <;> decide
  rw [d,e] at m
  exact m

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
