import Rule30.GridRevisitPhaseWheelEditRun

/-!
The diagnostic controls the same stationary detector. The elapsed time
before the changed cell counts towards the original report date.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
open HiddenTile.Register (detector)

variable {x : Row} {D k t : Nat} {i : Fin 4} {op : Op} {v : List Op}

theorem resume (q : 2647*v.length+6106+t+k=D)
    (h : Edge (run x t) (origin D v.length) .a i)
    (w : ∀r,r<origin D v.length → run x t r=west D v r) (s : Nat) :
    detector.fires (run x s) ↔ s+k=Dock.date D ∧ execute v i=1 := by
  unfold west at w
  obtain ⟨a,b⟩ := flow h w
  rw [←run_add,show origin D v.length-935*↑v.length=origin D 0 by unfold origin;omega] at a b
  obtain ⟨_,y,z⟩ := reports (D:=D) (n:=0) a b
  rw [←run_add,show t+2647*v.length+(2647*0+6106)=D-k by omega] at y z
  rw [Sentry.reached (k:=k) (by omega) y,z,show advance (execute v i) 0=execute v i from
    (by decide : ∀k,advance k 0=k) _]
  simp [signal]

theorem trigger (q : 2647*(v.length+1)+6106+t=D)
    (h : Edge x (origin D (v.length+1)) .a i)
    (w : ∀r,r<origin D (v.length+1) → x r=west D (op::v) r) (s : Nat) :
    detector.fires (run (changed x (origin D (v.length+1))) s) ↔
    s+(t+117)=Dock.date D ∧ execute (op::v) (control i)=1 := by
  simp only [west,List.length_cons,tape] at w
  obtain ⟨_,_,a,b⟩ := slot h w
  rw [show origin D (v.length+1)-935=origin D v.length by unfold origin;omega] at a b
  exact resume (v:=v) (t:=2530) (k:=t+117) (by omega) a b s

def switched (i : Fin 4) (u : List Op) (op : Op) (v : List Op) :=
  let D := steps (u++op::v)
  changed (run (install i (u++op::v)) (2647*u.length)) (origin D (v.length+1))

theorem diagnostic (i : Fin 4) (u : List Op) (op : Op) (v : List Op) (s : Nat) :
    detector.fires (run (switched i u op v) s) ↔
    s+arrival u=Dock.date (steps (u++op::v)) ∧ execute (op::v) (control (execute u i))=1 := by
  obtain ⟨a,b⟩ := Wheel.through i u (op::v)
  exact trigger (v:=v) (t:=2647*u.length) (by rw [steps,List.length_append,List.length_cons];omega) a b s

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
